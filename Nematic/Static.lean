module

public import Nematic.KernelBound

/-!
# Positivity of the static structure factor and its lattice Laplacian
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace Nematic


variable {ω : State} {X ι : Type} [Fintype X] [Fintype ι]

def PositiveKernel (c : Cell → ℝ) : Prop :=
  ∀ (I : Type) [Fintype I] (p : I → Cell) (f : I → ℝ),
    0 ≤ ∑ i, ∑ j, f i * f j * c (p i - p j)

theorem weighted_pull {g : X → X → ℝ}
    (h : ∀ u : X → ℝ, 0 ≤ ∑ x, ∑ y, u x * u y * g x y) (p : ι → X) (f : ι → ℝ) :
    0 ≤ ∑ i, ∑ j, f i * f j * g (p i) (p j) := by
  let u := fun x => ∑ i, if p i = x then f i else 0
  have he (a : X → ℝ) : ∑ x, u x * a x = ∑ i, f i * a (p i) := by
    simp only [u,Finset.sum_mul,ite_mul,zero_mul]
    rw [Finset.sum_comm]
    simp
  have hh := h u
  simp_rw [mul_assoc,← Finset.mul_sum] at hh
  rw [he] at hh
  simp_rw [he] at hh
  simpa only [Finset.mul_sum,mul_assoc] using hh

theorem TI.positive (h : TI ω) : PositiveKernel (qCorr ω 0) := by
  intro I _ p f
  let F := Finset.univ.image p
  let g : I → F := fun i => ⟨p i,Finset.mem_image_of_mem _ (Finset.mem_univ _)⟩
  let m := pull (inPatch F) ω
  have hh := weighted_pull (g := qCorr m) (qCorr_pos (h.1.rep _)) g f
  have hs (i j) : qCorr m (g i) (g j) = qCorr ω 0 (p i-p j) := by
    rw [qCorr_symm (h.1.rep _)]
    exact h.qdiff (p j) (p i)
  simpa only [hs] using hh

theorem PositiveKernel.lap {c : Cell → ℝ} (h : PositiveKernel c) :
    PositiveKernel (Nematic.lap c) := by
  intro I _ p f
  have he (a : Bool) :
      0 ≤ ∑ i, ∑ j, f i * f j * (2*c (p i-p j) - c (p i-p j+step a) - c (p i-p j-step a)) := by
    let z := fun u : I × Bool => if u.2 then p u.1 + step a else p u.1
    let b := fun u : I × Bool => if u.2 then -f u.1 else f u.1
    have hh := h _ z b
    simp only [Fintype.sum_prod_type,Fintype.sum_bool,z,b,ite_true,Bool.false_eq_true,ite_false,
      ← Finset.sum_add_distrib] at hh
    refine hh.trans_eq (Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_)
    rw [add_sub_add_right_eq_sub,show p i + step a - p j = p i - p j + step a by abel,
      show p i - (p j + step a) = p i - p j - step a by abel]
    ring
  simp only [Nematic.lap,Finset.mul_sum]
  simp_rw [Finset.sum_comm (s := (Finset.univ : Finset I)) (t := (Finset.univ : Finset Bool))]
  exact Finset.sum_nonneg fun a _ => he a

theorem PositiveKernel.form {c : Cell → ℝ} (h : PositiveKernel c) (F : Finset Cell)
    (f : Cell → ℝ) : 0 ≤ kernelForm F c f f := by
  have hh := h F (fun x => x.val) (fun x => f x.val)
  unfold kernelForm
  refine hh.trans_eq ?_
  rw [← Finset.sum_attach F (fun x => ∑ y ∈ F, f x * f y * c (x-y))]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_attach F (fun y => f i.val * f y * c (i.val-y))

end Nematic
