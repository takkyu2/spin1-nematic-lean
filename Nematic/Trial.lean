module

public import Nematic.GateTotal
public import Nematic.PointGroup

/-!
# From integral trial data to the affine variational lower bound
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace Nematic


namespace Strip

theorem total_gain (P : Marginals) (U : Op Bool) (J K : ℝ) :
    P.total U J K = 6*K -
      J*(∑ a : C, ∑ b : C, (P.combined U (a,b) (b,a)).re) +
      (K+J)*(∑ a : C, ∑ b : C, (P.combined U (a,b) (a,b)).re) := by
  rw [Marginals.total,Fin.sum_univ_three]
  simp only [Fintype.sum_bool,Marginals.unitGain,ite_true,Bool.false_eq_true,ite_false,
    show (1:C) ≠ 0 by decide,show (2:C) ≠ 0 by decide,show (2:C) ≠ 1 by decide,
    payoff,Marginals.combined,Complex.add_re,Finset.sum_add_distrib,← Finset.mul_sum]
  ring

def TrialCheck (G : Coupler) (B : ℤ) (P : Sheet) (q x y : ℤ) : Prop :=
  let d := Sheet.denominator G B
  let t := sheetSum G B P true
  let p := sheetSum G B P false
  12*x*d ≤ q*(t+p-4*d) ∧ 12*y*d ≤ q*(p-t)

theorem trial_check {G : Coupler} {B : ℤ} (P : Sheet) {q x y : ℤ}
    (hg : G.Sound) (hb : 0 < B) (hq : 0 < q) (hc : TrialCheck G B P q x y)
    {J : ℝ} (hj : 0 ≤ 1+2*J) :
    6 * (4/3 + (x:ℝ)/q + (1+2*J)*(y/q)) ≤ (P.rat B).total G.op J 1 := by
  have ht := pair_total P hg hb true
  have hp := pair_total P hg hb false
  simp only [ite_true] at ht
  simp only [Bool.false_eq_true,ite_false] at hp
  rw [total_gain,ht,hp]
  let d : ℝ := Sheet.denominator G B
  let t : ℝ := sheetSum G B P true
  let p : ℝ := sheetSum G B P false
  have hd : 0 < d := by unfold d; exact_mod_cast denom_pos hg hb
  have hx : 12*x*d ≤ q*(t+p-4*d) := by unfold d t p; exact_mod_cast hc.1
  have hy : 12*y*d ≤ q*(p-t) := by unfold d t p; exact_mod_cast hc.2
  change _ ≤ 6*1 - J*(t/d) + (1+J)*(p/d)
  field_simp
  linarith only [hx,mul_le_mul_of_nonneg_left hy hj]

theorem variational_lower {D : Type} [Fintype D] {A : Input D} (h : A.Exact)
    {G : Coupler} (hg : G.Sound) {q x y : ℤ} (hq : 0 < q)
    (hc : TrialCheck G A.base A.sheet q x y)
    {J : ℝ} (hj : 0 ≤ 1+2*J) {ω : State} (hm : Minimizes J 1 ω)
    (hs : PointGroup.Symmetric ω) :
    (x:ℝ)/q + (1+2*J)*(y/q) ≤ 5*cBond ω false + 3*(1+2*J)*dBond ω false := by
  have hh := h.source.variational (G.orthogonal hg) hm
  rw [hs.energy hm.1,h.data_eq] at hh
  linarith only [hh,trial_check A.sheet hg h.base_pos hq hc hj]

end Strip
end Nematic
