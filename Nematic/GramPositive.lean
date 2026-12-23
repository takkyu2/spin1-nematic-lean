module

public import Nematic.GramBounds

/-!
# Positivity from an exact Gram identity with a uniform residual allowance
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace Nematic


namespace Gram

variable {m s : ℕ} {P : Page}

theorem square_sum (P : Page) (x : Fin m → ℝ) :
    0 ≤ ∑ i, ∑ j : Fin m, x i * (approx P i j:ℝ) * x j := by
  simp only [approx,Int.cast_sum,Int.cast_mul,Finset.mul_sum,Finset.sum_mul]
  simp_rw [Finset.sum_comm (s:=Finset.univ) (t:=Finset.range 16)]
  apply Finset.sum_nonneg
  intro b _
  simp_rw [Finset.sum_comm (s:=Finset.univ) (t:=Finset.range 64)]
  apply Finset.sum_nonneg
  intro k _
  have hh := sq_nonneg (∑ i, x i * (feature P i b k:ℝ))
  rw [sq,Finset.sum_mul] at hh
  refine le_trans hh (le_of_eq ?_)
  apply Finset.sum_congr rfl
  intro i _
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun j _ => by ring

theorem pair_lower {x y a b d r : ℝ} (h : |a - b - d| ≤ r) :
    x * b * y + x * d * y - r * (x^2 + y^2)/2 ≤ x * a * y := by
  have h₀ : 0 ≤ r := (abs_nonneg _).trans h
  have hh := mul_le_mul_of_nonneg_right h (abs_nonneg (x*y))
  rw [← abs_mul] at hh
  have hl : |x*y| ≤ (x^2+y^2)/2 := by
    rw [abs_le]
    constructor
    · nlinarith only [sq_nonneg (x+y)]
    · nlinarith only [sq_nonneg (x-y)]
  linarith only [neg_le_abs ((a-b-d)*(x*y)),hh,mul_le_mul_of_nonneg_left hl h₀]

theorem cancellation (r : ℝ) (x : Fin m → ℝ) :
    ∑ i, ∑ j : Fin m, x i * (if (i:Fin m) = j then (m:ℝ)*r else 0) * x j =
    ∑ i, ∑ j, r * (x i^2+x j^2)/2 := by
  simp only [mul_ite,ite_mul,mul_zero,zero_mul,Finset.sum_ite_eq,Finset.mem_univ,↓reduceIte]
  simp only [mul_add,add_div,Finset.sum_add_distrib,Finset.sum_const,Finset.card_univ,
    Fintype.card_fin,nsmul_eq_mul,← Finset.mul_sum,← Finset.sum_div]
  simp only [Finset.mul_sum,Finset.sum_div]
  rw [← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i _ => by ring

theorem nonnegative (h : ValidRows m s P)
    (x : Fin m → ℝ) : 0 ≤ ∑ i, ∑ j : Fin m, x i * (coeff s P i j:ℝ) * x j := by
  let r := (tolerance m:ℝ)
  have ht : 0 ≤ (∑ i, ∑ j : Fin m, x i * (approx P i j:ℝ) * x j) +
        (∑ i, ∑ j : Fin m, x i * (if i = j then m*r else 0) * x j) -
        (∑ i, ∑ j, r*(x i^2+x j^2)/2) := by
    rw [cancellation,add_sub_cancel_right]
    exact square_sum P x
  refine ht.trans ?_
  simp only [← Finset.sum_add_distrib,← Finset.sum_sub_distrib]
  refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => pair_lower ?_
  have he := close h i.isLt j.isLt
  simp only [← Fin.ext_iff] at he
  unfold r
  exact_mod_cast he

end Gram
end Nematic
