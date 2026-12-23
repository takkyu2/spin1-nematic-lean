module

public import Nematic.GramCoeff
public import Nematic.GramRegions

/-!
# From certified integer entries to a two-sided residual estimate
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace Nematic


namespace Gram
variable {m s i j : ℕ} {P : Page}

def coeff (s : ℕ) (P : Page) (i j : ℕ) : ℤ :=
  (lifted s P i j : ℤ) - 8*shiftBias


theorem valid_weight (h : ValidRows m s P) (hi : i < m) :
    0 < (P i).weight ∧ (P i).weight ≤ 8 := by
  have hh := h.mass
  simp only [weights,every_true,Bool.and_eq_true,decide_eq_true_eq] at hh
  exact hh _ hi

theorem coeff_eq (h : ValidRows m s P) (hi : i < m) (j : ℕ) :
    coeff s P i j = (P i).weight *
      ((kept P i j : ℤ) - shiftBias + if i = j then (s:ℤ) else 0) := by
  rw [coeff,lifted]
  have hw := (valid_weight h hi).2
  simp only [beq_iff_eq, Nat.cast_add,Nat.cast_mul,Nat.cast_sub hw,Nat.cast_ofNat,apply_ite Nat.cast,
    Nat.cast_zero]
  ring


theorem closeLower (h : ValidRows m s P) (hi : i < m) (hj : j ≤ i) :
    coeff s P i j = coeff s P j i ∧
    |coeff s P i j - approx P i j - (if i = j then (m:ℤ) * tolerance m else 0)| ≤ tolerance m := by
  have hp := h.full i (Nat.zero_le _) hi j (Nat.zero_le _) hj
  simp only [ok,Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq] at hp
  constructor
  · rw [coeff,coeff,hp.1.1]
  · have hh := scalar_value P (hi.trans_le h.small) hj
    simp only [top,beq_iff_eq] at hp
    rw [coeff,abs_le]
    unfold center at hh
    split_ifs at * <;> omega

theorem close
    (h : ValidRows m s P) (hi : i < m) (hj : j < m) :
    |coeff s P i j - approx P i j - (if i = j then (m:ℤ) * tolerance m else 0)| ≤ tolerance m := by
  rcases le_total j i with ht|ht
  · exact (closeLower h hi ht).2
  · have hh := closeLower h hj ht
    rw [← hh.1,approx_symm]
    simpa only [eq_comm (a:=i) (b:=j)] using hh.2

end Gram
end Nematic
