module

public import Nematic.Ledger

/-!
# Kernel arithmetic for certifying several matrix entries with one product
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace Nematic


namespace Blocks

def isum (f : ℕ → ℤ) : ℕ → ℤ
  | 0 => 0
  | n+1 => isum f n + f n

theorem isum_eq (f : ℕ → ℤ) (n : ℕ) : isum f n = ∑ i ∈ Finset.range n, f i := by
  induction n <;> simp [isum,Finset.sum_range_succ, *]

def check (f : ℕ → Bool) : ℕ → Bool
  | 0 => true
  | n+1 => check f n && f n

theorem check_eq (f : ℕ → Bool) (n : ℕ) :
    check f n = true ↔ ∀ i < n, f i = true := by
  induction n <;> simp only [check,Nat.forall_lt_succ_right,Bool.and_eq_true, *]
  simp

structure Lane (X : Type) [Fintype X] where
  total : (X → ℤ) → ℤ
  idx : X → ℕ
  cap : ℕ
  spec : ∀ f, total f = ∑ x, f x
  inj : Function.Injective idx
  bound : ∀ x, idx x < cap

variable {X Y : Type} [Fintype X] [Fintype Y]

def fin (n : ℕ) [NeZero n] : Lane (Fin n) where
  total f := isum (fun i => f (Fin.ofNat n i)) n
  idx x := x.val
  cap := n
  spec f := by
    rw [isum_eq,← Fin.sum_univ_eq_sum_range]
    exact Finset.sum_congr rfl fun i _ => congrArg f (Fin.ext (Nat.mod_eq_of_lt i.isLt))
  inj := Fin.val_injective
  bound x := x.isLt

def Lane.prod (U : Lane X) (V : Lane Y) : Lane (X × Y) where
  total f := U.total fun i => V.total fun j => f (i,j)
  idx x := V.cap * U.idx x.1 + V.idx x.2
  cap := V.cap * U.cap
  spec f := by simp only [U.spec,V.spec,Fintype.sum_prod_type]
  inj := by
    intro x y he
    have hx := V.bound x.2
    have hy := V.bound y.2
    dsimp at he
    obtain hh | hh | hh := lt_trichotomy (U.idx x.1) (U.idx y.1)
    · have := Nat.mul_le_mul_left V.cap hh
      rw [Nat.mul_succ] at this
      omega
    · rw [hh] at he
      exact Prod.ext (U.inj hh) (V.inj (by omega))
    · have := Nat.mul_le_mul_left V.cap hh
      rw [Nat.mul_succ] at this
      omega
  bound x := by
    have := Nat.mul_le_mul_left V.cap (U.bound x.1)
    rw [Nat.mul_succ] at this
    exact lt_of_lt_of_le (Nat.add_lt_add_left (V.bound x.2) _) this

def Lane.rename (U : Lane X) (e : X ≃ Y) : Lane Y where
  total f := U.total fun i => f (e i)
  idx y := U.idx (e.symm y)
  cap := U.cap
  spec f := by rw [U.spec,e.sum_comp]
  inj := U.inj.comp e.symm.injective
  bound y := U.bound _

def base (w : ℕ) : ℤ := (2 : ℤ)^w
def place (w i : ℕ) : ℤ := Int.ofNat (1 <<< (w*i))

theorem place_eq (w i : ℕ) : place w i = base w ^ i := by
  simp [place,base,Nat.shiftLeft_eq,pow_mul]

theorem unique (U : Lane X) (f : X → ℤ) {b : ℤ}
    (hs : ∑ i, |f i| < b) (he : ∑ i, f i * b ^ U.idx i = 0) : ∀ i, f i = 0 := by
  let r := Finset.univ.toList.map fun i => (U.idx i,f i)
  have hz : Ledger.size r < b := by simpa [r,Ledger.size,Function.comp_def] using hs
  have hc : Ledger.code b r = 0 := by simpa [r,Ledger.code,Function.comp_def] using he
  intro i
  have h := Ledger.zero hz hc (fun j => if U.idx i = j then 1 else 0)
  simpa [Ledger.value,r,Function.comp_def,U.inj.eq_iff] using h

def norm (U : Lane X) (f : X → ℤ) := U.total fun i => |f i|

def pack (U : Lane X) (w : ℕ) (f : X → ℤ) := U.total fun i => f i * place w (U.idx i)

def test (U : Lane X) (V : Lane Y) (w : ℕ) (f g : X → Y → ℤ) (M : Y → Y → ℤ) : Bool :=
  decide (U.total (fun i => norm V (f i) * norm V (g i)) +
    V.total (fun j => norm V (M j)) < base w) &&
  (U.total (fun i => pack V (w*V.cap) (f i) * pack V w (g i)) ==
    pack V (w*V.cap) (fun j => pack V w (M j)))

theorem sound (U : Lane X) (V : Lane Y) (w : ℕ) (f g : X → Y → ℤ) (M : Y → Y → ℤ)
    (ht : test U V w f g M = true) : ∀ j k, ∑ i, f i j * g i k = M j k := by
  simp only [test,Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq,norm,pack,U.spec,V.spec,
    place_eq] at ht
  let diff : Y × Y → ℤ := fun a => (∑ i, f i a.1 * g i a.2) - M a.1 a.2
  have hs : ∑ a, |diff a| < base w := by
    refine lt_of_le_of_lt ?_ ht.1
    rw [Fintype.sum_prod_type]
    calc
      _ ≤ ∑ j, ∑ k, ((∑ i, |f i j| * |g i k|) + |M j k|) := by
        refine Finset.sum_le_sum fun j _ => Finset.sum_le_sum fun k _ => ?_
        exact (abs_sub ..).trans (add_le_add_left (by
          simpa only [abs_mul] using Finset.abs_sum_le_sum_abs (fun i => f i j * g i k)
            (Finset.univ : Finset X)) _)
      _ = _ := by
        simp only [Finset.sum_add_distrib]
        congr 1
        simp_rw [Finset.sum_comm (s:=(Finset.univ : Finset Y)) (t:=(Finset.univ : Finset X))]
        simp only [← Finset.mul_sum,← Finset.sum_mul]
  have hc : ∑ a, diff a * base w ^ (V.prod V).idx a = 0 := by
    rw [Fintype.sum_prod_type]
    change ∑ j, ∑ k, ((∑ i, f i j * g i k) - M j k) * base w ^ (V.cap * V.idx j + V.idx k) = 0
    have hp (n : ℕ) : base w ^ (V.cap*n) = base (w*V.cap) ^ n := by
      simp only [base,← pow_mul,mul_assoc]
    simp only [sub_mul,Finset.sum_sub_distrib,Finset.sum_mul,pow_add,hp]
    rw [sub_eq_zero]
    simp_rw [Finset.sum_comm (s:=(Finset.univ : Finset Y)) (t:=(Finset.univ : Finset X))]
    simpa only [Finset.sum_mul,Finset.mul_sum,mul_assoc,
      mul_comm,mul_left_comm] using ht.2
  exact fun j k => sub_eq_zero.mp (unique (V.prod V) diff hs hc (j,k))

end Blocks
end Nematic
