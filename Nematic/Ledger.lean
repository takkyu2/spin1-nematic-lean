module

public import Nematic.PointGroup

/-!
# Injectivity of a bounded integer encoding of finite coefficient lists
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace Nematic


namespace Ledger

abbrev Row := List (ℕ × ℤ)

def code (b : ℤ) (r : Row) : ℤ := (r.map fun z => z.2 * b^z.1).sum
def size (r : Row) : ℤ := (r.map fun z => |z.2|).sum
def value (f : ℕ → ℝ) (r : Row) : ℝ := (r.map fun z => (z.2:ℝ)*f z.1).sum
def first (r : Row) : ℤ := (r.map fun z => if z.1 = 0 then z.2 else 0).sum
def shift (r : Row) : Row :=
  r.map fun z => (z.1-1,if z.1 = 0 then 0 else z.2)
def minus (r : Row) : Row := r.map fun z => (z.1,-z.2)

@[simp] theorem code_cons (b : ℤ) (i : ℕ) (x : ℤ) (r : Row) :
    code b ((i,x)::r) = x*b^i + code b r := by simp [code]

@[simp] theorem size_cons (i : ℕ) (x : ℤ) (r : Row) :
    size ((i,x)::r) = |x| + size r := by simp [size]

@[simp] theorem value_cons (f : ℕ → ℝ) (i : ℕ) (x : ℤ) (r : Row) :
    value f ((i,x)::r) = x*f i + value f r := by simp [value]

theorem split (r : Row) (b : ℤ) : code b r = first r + b * code b (shift r) ∧
    |first r| ≤ size r ∧ size (shift r) ≤ size r := by
  induction r with
  | nil => simp [code,size,first,shift]
  | cons z r ih =>
    rcases z with ⟨i,x⟩
    have hf : first ((i,x)::r) = (if i=0 then x else 0) + first r := by simp [first]
    have hs : shift ((i,x)::r) = (i-1,if i=0 then 0 else x)::shift r := rfl
    rw [hf,hs,code_cons,code_cons,size_cons,size_cons,ih.1]
    cases i with
    | zero =>
      simp only [ite_true,pow_zero,mul_one,zero_mul,zero_add,abs_zero]
      exact ⟨by ring,(abs_add_le ..).trans (by gcongr; exact ih.2.1),
        ih.2.2.trans (le_add_of_nonneg_left (abs_nonneg _))⟩
    | succ n =>
      simp only [Nat.succ_ne_zero,ite_false,zero_add,Nat.add_sub_cancel,pow_succ]
      exact ⟨by ring,ih.2.1.trans (le_add_of_nonneg_left (abs_nonneg _)),by gcongr; exact ih.2.2⟩

theorem split_value (r : Row) (f : ℕ → ℝ) :
    value f r = first r * f 0 + value (fun i => f (i+1)) (shift r) := by
  induction r with
  | nil => simp [value,first,shift]
  | cons z r ih =>
    rcases z with ⟨i,x⟩
    have hf : first ((i,x)::r) = (if i=0 then x else 0) + first r := by simp [first]
    have hs : shift ((i,x)::r) = (i-1,if i=0 then 0 else x)::shift r := rfl
    rw [hf,hs,value_cons,value_cons,ih]
    cases i <;> simp <;> ring

theorem zero {b : ℤ} {r : Row} (hs : size r < b) (hc : code b r = 0) (f : ℕ → ℝ) :
    value f r = 0 := by
  obtain ⟨n,hn⟩ : ∃ n : ℕ, ∀ z ∈ r, z.1 ≤ n := by
    refine ⟨(r.map Prod.fst).toFinset.sup id,fun z hz => ?_⟩
    exact Finset.le_sup (f:=id) (List.mem_toFinset.mpr (List.mem_map_of_mem hz))
  induction n generalizing r f with
  | zero =>
    have he : value f r = code b r * f 0 := by
      clear hs hc
      induction r with
      | nil => simp [code,value]
      | cons z r ih =>
        rcases z with ⟨i,x⟩
        have hi : i = 0 := Nat.eq_zero_of_le_zero (hn _ List.mem_cons_self)
        rw [code_cons,value_cons,hi,ih (fun z hz => hn z (List.mem_cons_of_mem _ hz))]
        simp [add_mul]
    rw [he,hc,Int.cast_zero,zero_mul]
  | succ n ih =>
    obtain ⟨he,hf,hk⟩ := split r b
    have hd : b ∣ |first r| := by
      rw [dvd_abs]
      exact ⟨-code b (shift r),by linarith⟩
    have hz := abs_eq_zero.mp (Int.eq_zero_of_dvd_of_nonneg_of_lt (abs_nonneg _) (hf.trans_lt hs) hd)
    have hp : b ≠ 0 := (lt_of_le_of_lt ((abs_nonneg _).trans hf) hs).ne'
    rw [hc,hz,zero_add,eq_comm,mul_eq_zero,or_iff_right hp] at he
    rw [split_value,hz,Int.cast_zero,zero_mul,zero_add]
    refine ih (hk.trans_lt hs) he _ ?_
    intro z hz
    obtain ⟨y,hy,rfl⟩ := List.mem_map.mp hz
    have := hn _ hy
    dsimp
    omega

theorem map_neg {α A : Type} [AddCommGroup A] (s : List α) (f : α → A) :
    (s.map fun z => -f z).sum = -(s.map f).sum := by
  induction s <;> simp_all [add_comm]

theorem congr {b : ℤ} {r s : Row} (hs : size r + size s < b) (hc : code b r = code b s)
    (f : ℕ → ℝ) : value f r = value f s := by
  have he : size (r ++ minus s) = size r + size s := by simp [size,minus,Function.comp_def]
  have hk : code b (r ++ minus s) = code b r - code b s := by
    simp [code,minus,Function.comp_def,map_neg,sub_eq_add_neg]
  have hv : value f (r ++ minus s) = value f r - value f s := by
    simp [value,minus,Function.comp_def,map_neg,sub_eq_add_neg]
  rw [← sub_eq_zero,← hv]
  exact zero (he.trans_lt hs) (hk.trans (sub_eq_zero.mpr hc)) _

end Ledger
end Nematic
