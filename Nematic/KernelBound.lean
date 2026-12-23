module

public import Nematic.Envelope

/-!
# Summation by parts and the translation-invariant kernels
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace Nematic


variable {J K : ℝ} {F : Finset Cell} {ω : State} {f v : Cell → ℝ}

def lap (c : Cell → ℝ) (x : Cell) :=
  ∑ a, (2*c x - c (x+step a) - c (x-step a))

def stiffness (ω : State) := lap (qCorr ω 0)

def cBond (ω : State) (a : Bool) := qCorr ω 0 (step a)
def dBond (ω : State) (a : Bool) := dCorr ω 0 (step a)

def lowCoeff (J _K : ℝ) (ω : State) (a : Bool) :=
  -J * (cBond ω a - dBond ω a)
def highCoeff (J K : ℝ) (ω : State) (a : Bool) :=
  (K+J) * (cBond ω a + dBond ω a)

def graphForm (F : Finset Cell) (u w : Bool → ℝ) (f : Cell → ℝ) :=
  ∑ x ∈ F, ∑ a, (2*(u a + w a)*f x^2 + 2*(w a - u a)*f x*f (x+step a))

def kernelForm (F : Finset Cell) (c : Cell → ℝ) (v f : Cell → ℝ) :=
  ∑ x ∈ F, ∑ y ∈ F, v x * f y * c (x-y)

namespace Patch

theorem parts (hv : ∀ x, x ∉ F → v x = 0) (c : Cell → ℝ) :
    (∑ e ∈ links F, (v e.1 - v (tip e)) * (c e.1 - c (tip e))) =
      ∑ x ∈ F, v x * lap c x := by
  simp only [sub_mul,Finset.sum_sub_distrib]
  rw [start_sum _ _ (fun e h => by rw [hv _ h,zero_mul]),
    end_sum _ _ (fun e h => by rw [hv _ h,zero_mul]),← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [lap,Finset.mul_sum,← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun a _ => ?_
  simp only [tip,sub_add_cancel]
  ring

theorem graphs (hf : ∀ x, x ∉ F → f x = 0) (u w : Bool → ℝ) :
    (∑ e ∈ links F, (u e.2 * (f e.1 - f (tip e))^2 + w e.2 * (f e.1 + f (tip e))^2)) =
    graphForm F u w f := by
  let g := fun e : Link => (u e.2 + w e.2)*f e.1^2 + 2*(w e.2 - u e.2)*f e.1*f (tip e)
  let j := fun e : Link => (u e.2 + w e.2)*f (tip e)^2
  trans ∑ e ∈ links F, (g e + j e)
  · exact Finset.sum_congr rfl fun e _ => by dsimp [g,j]; ring
  rw [Finset.sum_add_distrib,start_sum _ g (fun e h => by simp [g,hf _ h]),
    end_sum _ j (fun e h => by simp [j,hf _ h]),← Finset.sum_add_distrib,graphForm]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun a _ => ?_
  simp only [g,j,tip,sub_add_cancel]
  ring

theorem dirichlet_eq (hv : ∀ x, x ∉ F → v x = 0) :
    dirichlet (bonds F) (v ∘ inPatch (region F)) = graphForm F (fun _ => 1) (fun _ => 0) v := by
  have he := edge_sum F (fun x y => (v x-v y)^2)
  refine he.trans ?_
  simpa only [one_mul,zero_mul,add_zero] using graphs hv (fun _ => 1) (fun _ => 0)

theorem bond_eq (h : TI ω) (hf : ∀ x, x ∉ F → f x = 0) (J K : ℝ) :
    (∑ e ∈ bonds F, bondMoment J K (pull (inPatch (region F)) ω)
      (f ∘ inPatch (region F)) e.1 e.2) =
    graphForm F (lowCoeff J K ω) (highCoeff J K ω) f := by
  refine (edge_sum F (bondMoment J K ω f)).trans ?_
  rw [← graphs hf]
  refine Finset.sum_congr rfl fun e _ => ?_
  rw [bondMoment,h.qdiff,h.ddiff,tip,add_sub_cancel_left]
  rfl

theorem response_eq (h : TI ω) (hf : ∀ x, x ∉ F → f x = 0) (hv : ∀ x, x ∉ F → v x = 0) :
    responseForm (bonds F) (pull (inPatch (region F)) ω)
      (f ∘ inPatch (region F)) (v ∘ inPatch (region F)) =
    kernelForm F (stiffness ω) v f := by
  let B := fun x y => (v x-v y) * ∑ z : region F, f z.val *
    (qCorr ω z.val x - qCorr ω z.val y)
  refine (edge_sum F B).trans ?_
  have he (e : Link) : B e.1 (tip e) =
      ∑ z ∈ F, f z * ((v e.1 - v (tip e)) * (qCorr ω z e.1 - qCorr ω z (tip e))) := by
    unfold B
    rw [site_sum F (fun z => f z * (qCorr ω z e.1 - qCorr ω z (tip e)))
      (fun x hx => by rw [hf _ hx,zero_mul]),Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ => mul_left_comm ..
  simp_rw [he]
  rw [Finset.sum_comm,kernelForm,Finset.sum_comm (s := F) (t := F)]
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [← Finset.mul_sum,parts hv (qCorr ω y),Finset.mul_sum]
  refine Finset.sum_congr rfl fun x _ => ?_
  have hh : lap (qCorr ω y) x = stiffness ω (x-y) := by
    unfold lap stiffness
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [h.qdiff y x,h.qdiff y (x+step a),h.qdiff y (x-step a),
      show x+step a-y = x-y+step a by abel,show x-step a-y = x-y-step a by abel]
  rw [hh]
  ring

end Patch

theorem Minimizes.kernel_bound (h : Minimizes J K ω) (ht : 0 ≤ K+2*J) (hu : 0 ≤ -J)
    (hf : ∀ x, x ∉ F → f x = 0) (hv : ∀ x, x ∉ F → v x = 0) :
    4*K * kernelForm F (stiffness ω) v f ≤ K * graphForm F (fun _ => 1) (fun _ => 0) v +
      3 * graphForm F (lowCoeff J K ω) (highCoeff J K ω) f := by
  rw [← Patch.response_eq h.1 hf hv,← Patch.dirichlet_eq hv,← Patch.bond_eq h.1 hf]
  exact h.frame_bound ht hu (Patch.neighborhood F) _ _ fun x hx => ⟨hf _ hx,hv _ hx⟩

end Nematic
