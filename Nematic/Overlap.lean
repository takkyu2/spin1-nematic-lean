module

public import Nematic.Grid

/-!
# Overlap fractions for square cutoffs
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace Nematic


namespace Spectral

def overlap (L : ℕ) (v : Cell) : ℝ :=
  (∑ x ∈ square L, if x+v ∈ square L then (1:ℝ) else 0) / volume L

theorem overlap_block (L : ℕ) (v : Cell) :
    overlap L v = block L (fun x => if liftSite L x+v ∈ square L then (1:ℝ) else 0) := by
  rw [overlap,block_formula,square_map,Finset.sum_map]

@[simp] theorem overlap_zero (L : ℕ) : overlap L 0 = 1 := by
  rw [overlap_block,square_map]
  simp [block_const]

theorem overlap_step (a : Bool) (v : Cell) :
    Tendsto (fun L => overlap L (v + step a) - overlap L v) atTop (𝓝 0) := by
  apply squeeze_zero_norm (a := fun L : ℕ => (2:ℝ) / (L + 3 : ℝ)) _
    (tendsto_const_nhds.div_atTop (tendsto_atTop_add_const_right _ 3 tendsto_natCast_atTop_atTop))
  intro L
  let u := project L (step a)
  let f := fun x => if x+v ∈ square L then (1:ℝ) else 0
  have hp : block L (fun j => f (liftSite L (j+u))) = overlap L v := by
    rw [overlap_block]
    exact Equiv.sum_comp (Equiv.addRight u) (fun j => (volume L)⁻¹ • f (liftSite L j))
  have hq : block L (fun j => f (liftSite L j + step a)) = overlap L (v+step a) := by
    simp only [overlap_block,f,add_right_comm _ (step a) v,add_assoc]
  rw [← hp,← hq]
  simp only [block,← Finset.sum_sub_distrib,← smul_sub]
  refine (norm_block L _).trans ?_
  rw [block_formula,volume_eq,div_le_div_iff₀ (by positivity) (by positivity)]
  have he (j : Site L) :
      ‖f (liftSite L j + step a) - f (liftSite L (j+u))‖ ≤
      if seam L j a then (2:ℝ) else 0 := by
    split
    · unfold f
      split_ifs <;> norm_num
    · rename_i hn
      rw [show liftSite L (j + u) = _ from off_seam j a hn,sub_self,norm_zero]
  have ht := Finset.sum_le_sum (s := Finset.univ) fun j _ => he j
  rw [seam_sum] at ht
  nlinarith [mul_le_mul_of_nonneg_right ht (show 0 ≤ (L + 3 : ℝ) by positivity)]

theorem overlap_limit (v : Cell) : Tendsto (fun L => overlap L v) atTop (𝓝 1) := by
  let P (z : Cell) := Tendsto (fun L => overlap L z) atTop (𝓝 1)
  have he (a : Bool) (z : Cell) : P (z + step a) ↔ P z := by
    have hb := overlap_step a z
    constructor
    · intro hz
      simpa only [sub_sub_cancel,sub_zero] using hz.sub hb
    · intro hz
      simpa only [sub_add_cancel,zero_add] using hb.add hz
  change P v
  rw [constant_of_steps P (fun a z => propext (he a z)) v]
  simp [P]

end Spectral
end Nematic
