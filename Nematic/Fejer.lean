module

public import Nematic.Overlap

/-!
# Positive Fejér sums and exact recovery of the local moments
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace Nematic


namespace Spectral
variable {ω : State} {c : Cell → ℝ}

def poly (F : Finset Cell) (c : Cell → ℝ) : Symbol :=
  ∑ x ∈ F, ∑ y ∈ F, c (x-y) • cs (x-y)

def fejer (L : ℕ) (c : Cell → ℝ) := (volume L)⁻¹ • poly (square L) c

theorem poly_eval (F : Finset Cell) (c : Cell → ℝ) (k : Zone) :
    poly F c k = kernelForm F c (fun x => cs x k) (fun x => cs x k) +
      kernelForm F c (fun x => sn x k) (fun x => sn x k) := by
  simp only [poly,ContinuousMap.sum_apply,ContinuousMap.smul_apply,smul_eq_mul,cs_sub,
    kernelForm,← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

theorem fejer_pos (h : PositiveKernel c) (L : ℕ) (k : Zone) :
    0 ≤ fejer L c k := by
  rw [fejer,ContinuousMap.smul_apply,smul_eq_mul,poly_eval]
  exact mul_nonneg (inv_nonneg.mpr (volume_pos L).le) (add_nonneg (h.form _ _) (h.form _ _))

theorem shift_sum (L : ℕ) (v : Cell) (c : Cell → ℝ) :
    (∑ x ∈ square L, ∑ y ∈ square L, if x-y = v then c (x-y) else 0) =
    volume L * overlap L v * c v := by
  rw [overlap,mul_div_cancel₀ _ (volume_pos L).ne',Finset.sum_mul,Finset.sum_comm]
  refine Finset.sum_congr rfl fun y _ => ?_
  have he (x : Cell) : (if x-y = v then c (x-y) else (0:ℝ)) = if y+v = x then c v else 0 := by
    by_cases ha : x-y=v
    · simp [ha,show y+v = x by rw [← ha]; abel]
    · rw [ite_eq_right ha,ite_eq_right (fun h => ha (by rw [← h]; abel))]
  simp only [he,Finset.sum_ite_eq,ite_mul,one_mul,zero_mul]

theorem fejer_coeff (L : ℕ) (v : Cell) (c : Cell → ℝ) :
    weighted uniform (fejer L c) (cs v) =
    (overlap L (-v) * c (-v) + overlap L v * c v)/2 := by
  have he (u : Cell) : uniform (c u • cs u * cs v) =
      ((if u = -v then c u else 0) + (if u=v then c u else 0))/2 := by
    rw [smul_mul_assoc,cs_mul,map_smul,map_smul,map_add,uniform_cs,uniform_cs]
    simp only [smul_eq_mul,add_eq_zero_iff_eq_neg,sub_eq_zero]
    split_ifs <;> ring
  change uniform (fejer L c * cs v) = _
  simp only [fejer,poly,smul_mul_assoc,Finset.sum_mul,map_sum,map_smul,smul_eq_mul]
  have hh (u : Cell) : c u * uniform (cs u * cs v) =
      ((if u = -v then c u else 0) + (if u=v then c u else 0))/2 := by
    simpa only [smul_mul_assoc,map_smul,smul_eq_mul] using he u
  simp only [hh,← Finset.sum_div,Finset.sum_add_distrib,shift_sum]
  have hp := volume_pos L
  field_simp

theorem fejer_cluster (hp : PositiveKernel c) :
    ∃ M, Cluster (fun L => weighted uniform (fejer L c)) M := by
  apply cluster _ (fun L => uniform_inc.weighted (fejer_pos hp L)) (m := c 0)
  intro L
  have h := fejer_coeff L 0 c
  simp only [cs_zero,neg_zero,overlap_zero,one_mul] at h
  exact h.trans (by ring)

theorem Cluster.coeff {M : Functional} (h : Cluster (fun L => weighted uniform (fejer L c)) M)
    (he : ∀ z, c (-z) = c z) (v : Cell) : M (cs v) = c v := by
  apply h.value
  simp only [fejer_coeff,he]
  convert (((overlap_limit (-v)).mul_const (c v)).add
    ((overlap_limit v).mul_const (c v))).div_const 2 using 2
  ring

theorem stiff_even (h : TI ω) (x : Cell) : stiffness ω (-x) = stiffness ω x := by
  unfold stiffness lap
  apply Finset.sum_congr rfl
  intro a _
  rw [show -x+step a = -(x-step a) by abel,show -x-step a = -(x+step a) by abel]
  simp only [qCorr_even h]
  ring

end Spectral
end Nematic
