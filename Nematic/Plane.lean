module

public import Nematic.Fejer

/-!
# Sine and cosine tests and the exact boundary factors
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace Nematic


namespace Spectral

variable {ω : State} {J K : ℝ}

def cut (F : Finset Cell) (f : Cell → ℝ) (x : Cell) := if x ∈ F then f x else 0

theorem kernel_cut (F : Finset Cell) (c f : Cell → ℝ) (t : ℝ) :
    kernelForm F c (t • cut F f) (cut F f) = t * kernelForm F c f f := by
  simp only [kernelForm,Pi.smul_apply,smul_eq_mul,Finset.mul_sum]
  refine Finset.sum_congr rfl fun x hx => Finset.sum_congr rfl fun y hy => ?_
  simp [cut,hx,hy,mul_assoc]

theorem graph_scale (F : Finset Cell) (u w : Bool → ℝ) (f : Cell → ℝ) (t : ℝ) :
    graphForm F u w (t • f) = t^2 * graphForm F u w f := by
  simp only [graphForm,Pi.smul_apply,smul_eq_mul,Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

def dispersion (L : ℕ) (u w : Bool → ℝ) : Symbol :=
  ∑ a, ((2 * (u a + w a)) • (1:Symbol) +
    (2 * (w a - u a) * overlap L (step a)) • cs (step a))

theorem graph_cut (L : ℕ) (u w : Bool → ℝ) (k : Zone) :
    graphForm (square L) u w (cut (square L) (fun x => cs x k)) +
    graphForm (square L) u w (cut (square L) (fun x => sn x k)) =
      volume L * dispersion L u w k := by
  unfold graphForm dispersion
  simp_rw [← Finset.sum_add_distrib]
  rw [Finset.sum_comm,ContinuousMap.sum_apply,Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  let C := 2*(u a+w a)
  let D := 2*(w a-u a)
  trans ∑ x ∈ square L, (C + D * (if x+step a ∈ square L then (1:ℝ) else 0) * cs (step a) k)
  · refine Finset.sum_congr rfl fun x hx => ?_
    have he := cs_sub (x+step a) x k
    rw [add_sub_cancel_left] at he
    simp only [cut,hx,ite_true,C,D]
    split
    · rw [he]
      linear_combination 2*(u a+w a) * (pythagoras x k)
    · linear_combination 2*(u a+w a) * (pythagoras x k)
  rw [Finset.sum_add_distrib,Finset.sum_const,nsmul_eq_mul,square_card]
  simp only [← Finset.sum_mul,← Finset.mul_sum,ContinuousMap.add_apply,ContinuousMap.one_apply,
    ContinuousMap.smul_apply,smul_eq_mul,overlap,C,D]
  push_cast
  rw [volume_eq]
  field_simp

theorem plane_bound (h : Minimizes J K ω) (ht : 0 ≤ K+2*J) (hu : 0 ≤ -J)
    (L : ℕ) (k : Zone) (t : ℝ) :
    4*K*t * fejer L (stiffness ω) k ≤
    K*t^2 * dispersion L (fun _ => 1) (fun _ => 0) k +
    3 * dispersion L (lowCoeff J K ω) (highCoeff J K ω) k := by
  let F := square L
  have hh (f : Cell → ℝ) := h.kernel_bound ht hu (F := F) (v := t • cut F f)
    (f := cut F f) (fun x hx => by simp [cut,hx]) (fun x hx => by simp [cut,hx])
  have hm := add_le_add (hh (fun x => cs x k)) (hh (fun x => sn x k))
  simp only [F,kernel_cut,graph_scale] at hm
  rw [fejer,ContinuousMap.smul_apply,smul_eq_mul,poly_eval,
    show ∀ a b : ℝ, a * ((volume L)⁻¹ * b) = a * b / volume L from
      fun a b => by ring,div_le_iff₀ (volume_pos L)]
  linarith only [hm,congrArg (K*t^2 * ·) (graph_cut L (fun _ => 1) (fun _ => 0) k),
    congrArg ((3:ℝ) * ·) (graph_cut L (lowCoeff J K ω) (highCoeff J K ω) k)]

end Spectral
end Nematic
