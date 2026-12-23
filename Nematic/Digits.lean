module

public import Nematic.ScalarOp
public import Nematic.Blocks

/-!
# Coordinates of a finite spin configuration as a ternary numeral
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace Nematic


namespace Digits
open Angular

variable {n : ℕ}

def rank (s : Config (Fin n)) := ∑ i, (s i).val * 3^i.val

def digit (r i : ℕ) := r/(3^i)%3

def unrank (n r : ℕ) : Config (Fin n) := fun i => ⟨digit r i.val,Nat.mod_lt _ (by decide)⟩

theorem rank_step (s : Config (Fin (n+1))) :
    rank s = (s 0).val + 3*rank (s ∘ Fin.succ) := by
  rw [rank,Fin.sum_univ_succ,rank,Finset.mul_sum]
  simp only [Fin.val_zero,pow_zero,mul_one,Fin.val_succ,Function.comp_apply,pow_succ]
  congr 1
  exact Finset.sum_congr rfl fun i _ => by ring

theorem rank_lt (s : Config (Fin n)) : rank s < 3^n := by
  induction n with
  | zero => simp [rank]
  | succ n ih =>
    have := ih (s ∘ Fin.succ)
    have := (s 0).isLt
    rw [rank_step,pow_succ]
    omega

theorem digit_rank (s : Config (Fin n)) (i : Fin n) : digit (rank s) i.val = (s i).val := by
  induction n with
  | zero => exact Fin.elim0 i
  | succ n ih =>
    rw [rank_step]
    cases i using Fin.cases with
    | zero => simp [digit,Nat.mod_eq_of_lt (s 0).isLt]
    | succ j =>
      rw [digit,Fin.val_succ,pow_succ',← Nat.div_div_eq_div_mul,Nat.add_mul_div_left _ _ (by decide),
        Nat.div_eq_of_lt (s 0).isLt,zero_add]
      exact ih _ _

@[simp] theorem unrank_rank (s : Config (Fin n)) : unrank n (rank s) = s :=
  funext fun i => Fin.ext (digit_rank s i)

theorem rank_unrank (r : ℕ) (hr : r < 3^n) : rank (unrank n r) = r := by
  induction n generalizing r with
  | zero => simpa [rank] using (show 0 = r by simp at hr; omega)
  | succ n ih =>
    rw [rank_step]
    have h : unrank (n+1) r ∘ Fin.succ = unrank n (r/3) := by
      funext i
      apply Fin.ext
      simp only [Function.comp_apply,unrank,digit,Fin.val_succ,pow_succ',Nat.div_div_eq_div_mul]
    rw [h,ih _ (by rw [Nat.div_lt_iff_lt_mul (by decide)]; simpa [pow_succ] using hr)]
    simpa [unrank,digit] using Nat.mod_add_div r 3

theorem rank_update (s : Config (Fin n)) (i : Fin n) (a : C) :
    rank (Function.update s i a) + (s i).val * 3^i.val = rank s + a.val * 3^i.val := by
  rw [rank,rank,← Finset.sum_erase_add _ _ (Finset.mem_univ i),
    ← Finset.sum_erase_add _ (fun j => (s j).val * 3^j.val) (Finset.mem_univ i),
    Function.update_self,add_right_comm]
  congr 2
  apply Finset.sum_congr rfl
  intro j hj
  rw [Function.update_of_ne (Finset.mem_erase.mp hj).1]

theorem formula (s : Config (Fin n)) (i j : Fin n) (h : i ≠ j) (a b : C) :
    rank (Function.update (Function.update s i a) j b) =
    rank s + a.val * 3^i.val + b.val * 3^j.val - (s i).val * 3^i.val - (s j).val * 3^j.val := by
  have he := rank_update (Function.update s i a) j b
  rw [Function.update_of_ne h.symm] at he
  have := rank_update s i a
  omega

end Digits
end Nematic
