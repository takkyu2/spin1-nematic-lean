module

public import Nematic.ParityPositive

/-!
# Uniqueness of rectangular signed radix encodings
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace Nematic


namespace Tile.Code
open Gram Finset

def group (b : ℤ) (n : ℕ) (f : ℕ → ℤ) := ∑ i ∈ range n, f i * b^i

theorem tight {b : ℤ} (hb : 0 < b) {n : ℕ} {f : ℕ → ℤ} (h : ∀ i < n, |f i| < b) :
    |group b n f| < b^n ∧ (group b n f = 0 → ∀ i < n, f i = 0) := by
  induction n with
  | zero => simp [group]
  | succ n ih =>
    have ht := ih fun i hi => h i (by omega)
    have hn := h n (by omega)
    have hp := pow_pos hb n
    rw [group,sum_range_succ]
    change |group b n f + f n * b^n| < _ ∧ (group b n f + f n * b^n = 0 → _)
    constructor
    · refine (abs_add_le ..).trans_lt ?_
      rw [abs_mul,abs_of_pos hp,pow_succ']
      have he := mul_le_mul_of_nonneg_right (by omega : |f n| ≤ b-1) hp.le
      linarith only [ht.1,he]
    · intro hh
      have hz : f n = 0 := by
        by_contra hc
        have hn' : 1 ≤ |f n| := by have := abs_pos.mpr hc; omega
        have he := ht.1
        rw [eq_neg_of_add_eq_zero_left hh,abs_neg,abs_mul,abs_of_pos hp] at he
        exact he.not_ge (le_mul_of_one_le_left hp.le hn')
      rw [hz,zero_mul,add_zero] at hh
      intro i hi
      rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hi) with t|t
      · exact ht.2 hh _ t
      · exact t.symm ▸ hz

def rect (b : ℤ) (h m : ℕ) (f : ℕ → ℕ → ℤ) :=
  group (b^m) h fun q => group b m (f q)

theorem unique {b : ℤ} (hb : 0 < b) {h m : ℕ} {f g : ℕ → ℕ → ℤ}
    (ht : ∀ q < h, ∀ i < m, |f q i - g q i| < b)
    (he : rect b h m f = rect b h m g) : ∀ q < h, ∀ i < m, f q i = g q i := by
  let w q i := f q i - g q i
  have hi (q) (hq : q < h) := tight hb (f:=w q) (ht q hq)
  have hz : group (b^m) h (fun q => group b m (w q)) = 0 := by
    simpa only [w,rect,group,sub_mul,sum_sub_distrib] using sub_eq_zero.mpr he
  have hs := (tight (pow_pos hb m) (fun q hq => (hi q hq).1)).2 hz
  intro q hq i hii
  exact sub_eq_zero.mp ((hi q hq).2 (hs q hq) i hii)

def B : ℤ := 2^56

def up (x : ℤ) (k : ℕ) : ℤ :=
  match x with
  | .ofNat a => Int.ofNat (a <<< k)
  | .negSucc a => -Int.ofNat ((a+1) <<< k)

theorem up_eq (x : ℤ) (k : ℕ) : up x k = x * (2:ℤ)^k := by
  cases x <;> simp [up,Nat.shiftLeft_eq,Int.negSucc_eq]
  ring

def slots (m x : ℕ) := x &&& ((1 <<< (56*m))-1)

theorem slots_eq (m x : ℕ) :
    (slots m x:ℤ) = group B m (fun i => ((x >>> (56*i)) % (2^56):ℕ)) := by
  rw [slots,Nat.shiftLeft_eq,one_mul,Nat.and_two_pow_sub_one_eq_mod,pow_mul,low_digits,Nat.cast_sum]
  simp only [group,B,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat]

def ones (m : ℕ) := slots m (replicateBits 1 56 10)

theorem ones_eq {m : ℕ} (hm : m ≤ 1024) :
    (ones m:ℤ) = group B m (fun _ => 1) := by
  rw [ones,slots_eq]
  refine sum_congr rfl fun i hi => ?_
  have ht : i < 2^10 := (mem_range.mp hi).trans_le hm
  have he : (replicateBits 1 56 10 >>> (56*i)) % 2^56 = 1 := by
    rw [replicated _ _ _ (by decide)]
    apply Nat.eq_of_testBit_eq
    intro j
    rw [Nat.testBit_mod_two_pow,Nat.testBit_shiftRight,Nat.mul_comm 56 i]
    have h₁ : Nat.testBit 1 j = decide (j < 1) := Nat.testBit_two_pow_sub_one 1 j
    rw [h₁]
    by_cases hj : j < 56
    · rw [mask_test (by decide : 1 ≤ 56) ht hj,decide_eq_true hj,Bool.true_and]
    · simp [hj,show ¬j < 1 by omega]
  simp only [he,Nat.cast_one]

end Tile.Code
end Nematic
