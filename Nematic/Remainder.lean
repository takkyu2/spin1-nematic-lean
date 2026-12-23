module

public import Nematic.Walks

/-!
# Explicit telescoping remainders for the two infrared moments
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace Nematic


namespace Spectral

def evenMass (i : ℕ) : ℝ := bin (2*i) * bin i ^ 2
def allowance (i : ℕ) : ℝ := (2*i+2) * evenMass i

theorem evenMass_pos (i : ℕ) : 0 < evenMass i := mul_pos (bin_pos _) (pow_pos (bin_pos _) _)

theorem evenMass_ratio (i : ℕ) :
    32 * ((i:ℝ)+1)^3 * evenMass (i+1) =
      (4*i+1)*(4*i+3)*(2*i+1)*evenMass i := by
  have hs (n : ℕ) : bin (n+1) = (2*n+1) * bin n / (2*((n:ℝ)+1)) := by
    rw [eq_div_iff (by positivity),mul_comm,bin_step]
  rw [evenMass,evenMass,Nat.mul_succ,show 2*i+2=2*i+1+1 by omega,
      hs (2*i+1),hs (2*i),hs i]
  push_cast
  field_simp
  ring

theorem evenMass_charge (i : ℕ) : evenMass i + allowance (i+1) ≤ allowance i := by
  unfold allowance
  push_cast
  apply le_of_mul_le_mul_left _ (show 0 < 32 * ((i:ℝ)+1)^3 by positivity)
  have hp := evenMass_pos i
  have hq : 0 ≤ (2*i+1)*(26*i+20)*evenMass i := by positivity
  linear_combination (2*((i:ℝ)+1)+2)*evenMass_ratio i + hq

theorem paired_average (i : ℕ) : uniform (binPair i) = evenMass i := by
  rw [binPair,map_add,map_smul,map_smul,even_integral,odd_integral,smul_eq_mul,
    smul_eq_mul,mul_zero,add_zero]
  rfl

theorem paired_gradient (i : ℕ) :
    uniform (binPair i * (1-gamma)) + evenMass (i+1) ≤ evenMass i := by
  rw [mul_sub,mul_one,map_sub,paired_average,binPair,add_mul,smul_mul_assoc,
    smul_mul_assoc,← pow_succ,← pow_succ,map_add,map_smul,map_smul,smul_eq_mul,
    smul_eq_mul,odd_integral,mul_zero,zero_add,
    show 2*i+1+1=2*(i+1) by omega,even_integral]
  have := mul_le_mul_of_nonneg_right (bin_decr (show 2*i+1 ≤ 2*(i+1) by omega)) (sq_nonneg (bin (i+1)))
  unfold evenMass
  linarith

def rest (i j : ℕ) : Symbol := binPoly (2*j+1) - binPoly (2*i)

theorem rest_step (i j : ℕ) : rest i j = binPair i + rest (i+1) j := by
  rw [rest,rest,binPair,show 2*(i+1)=2*i+1+1 by omega,binPoly_step (2*i+1),binPoly_step (2*i)]
  abel

theorem rest_start (i : ℕ) : rest i i = bin (2*i) • gamma^(2*i) := by
  rw [rest,binPoly_step,add_sub_cancel_left]

theorem rest_estimates {i j : ℕ} (h : i ≤ j) :
    (∀ k, 0 ≤ rest i j k) ∧ uniform (rest i j) ≤ allowance i ∧
      uniform (rest i j * (1-gamma)) ≤ evenMass i := by
  induction h using Nat.decreasingInduction with
  | self =>
    rw [rest_start]
    refine ⟨fun k => ?_, ?_, ?_⟩
    · change 0 ≤ bin (2*j) * gamma k ^ (2*j)
      exact mul_nonneg (bin_pos _).le (Even.pow_nonneg (even_two_mul j) _)
    · rw [map_smul,smul_eq_mul,even_integral,allowance]
      exact le_mul_of_one_le_left (evenMass_pos j).le (by linarith [(Nat.cast_nonneg (α:=ℝ) j)])
    · rw [smul_mul_assoc,mul_sub,mul_one,← pow_succ,map_smul,map_sub,even_integral,
        odd_integral,sub_zero,smul_eq_mul]
      exact le_rfl
  | of_succ i _ ih =>
    rw [rest_step]
    refine ⟨fun k => add_nonneg (binPair_nn i k) (ih.1 k),?_,?_⟩
    · rw [map_add,paired_average]
      exact (add_le_add_right ih.2.1 _).trans (evenMass_charge i)
    · rw [add_mul,map_add]
      exact (add_le_add_right ih.2.2 _).trans (paired_gradient i)

end Spectral
end Nematic
