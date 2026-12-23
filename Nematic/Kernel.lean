module

public import Nematic.Thermodynamics

/-!
# Quadrupole averages and the thermodynamic Bragg intensity
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace Nematic


section Kernel
variable {I J X : Type} [Fintype I] [Fintype J] [Fintype X]

def qKernel (m : Table X) (A : Mat) (f : I → X) (g : J → X) :=
  ∑ i, ∑ j, (two m (f i) (g j) A A).re

def qSum (A : Mat) (f : I → X) := ∑ i, put (f i) A

theorem qKernel_eq {m : Table X} (hm : Rep m) {A : Mat} (ha : Aᴴ = A)
    (f : I → X) (g : J → X) :
    qKernel m A f g = (moment m ((qSum A f)ᴴ * qSum A g)).re := by
  simp only [qSum,Matrix.conjTranspose_sum,put_adj,ha,Finset.sum_mul]
  simp only [Finset.mul_sum,moment_sum,put_pair m hm,Complex.re_sum,qKernel]

theorem qKernel_pos {m : Table X} (hm : Rep m) {A : Mat} (ha : Aᴴ = A)
    (f : I → X) : 0 ≤ qKernel m A f f := by
  rw [qKernel_eq hm ha]
  exact hm.square _

theorem qKernel_polar {m : Table X} (hm : Rep m) {A : Mat} (ha : Aᴴ = A)
    (f : I → X) (g : J → X) (c d : ℝ) :
    2 * (c*d*qKernel m A f g) ≤ c^2*qKernel m A f f + d^2*qKernel m A g g := by
  simp only [qKernel_eq hm ha]
  let B := qSum A f
  let D := qSum A g
  have he : (moment m (Dᴴ * B)).re = (moment m (Bᴴ * D)).re := by
    simpa only [Matrix.conjTranspose_mul,Matrix.conjTranspose_conjTranspose,Complex.conj_re] using
      congrArg Complex.re (hm.adj (Bᴴ * D))
  have hh := hm.square ((c:ℂ) • B - (d:ℂ) • D)
  simp only [Matrix.conjTranspose_sub, Matrix.conjTranspose_smul, Complex.star_def,
    Complex.conj_ofReal, sub_mul,mul_sub,smul_mul_assoc,mul_smul_comm,moment_sub,moment_smul,
    Complex.sub_re,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero,he] at hh
  change 2 * (c*d*(moment m (Bᴴ * D)).re) ≤
    c^2 * (moment m (Bᴴ * B)).re + d^2 * (moment m (Dᴴ * D)).re
  linarith only [hh]

omit [Fintype X] in
theorem two_pull {Y : Type} (f : X → Y) (m : Table Y) (x y : X) (A B : Mat) :
    two (fun w => m (relabel f w)) x y A B = two m (f x) (f y) A B := rfl

omit [Fintype X] in
theorem Local.qKernel_pos {ω : Table X} (h : Local ω) {A : Mat} (ha : Aᴴ = A)
    (f : I → X) : 0 ≤ qKernel ω A f f := by
  let F := Finset.univ.image f
  let g : I → F := fun i => ⟨f i, Finset.mem_image_of_mem f (Finset.mem_univ _)⟩
  exact Nematic.qKernel_pos (ensemble_family (h _ (inPatch F))) ha g

omit [Fintype X] in
theorem Local.qKernel_polar {ω : Table X} (h : Local ω) {A : Mat} (ha : Aᴴ = A)
    (f : I → X) (g : J → X) (c d : ℝ) :
    2*(c*d*qKernel ω A f g) ≤ c^2*qKernel ω A f f + d^2*qKernel ω A g g := by
  let F := Finset.univ.image f ∪ Finset.univ.image g
  let f' : I → F := fun i => ⟨f i, Finset.mem_union_left _ (Finset.mem_image_of_mem f
    (Finset.mem_univ _))⟩
  let g' : J → F := fun i => ⟨g i, Finset.mem_union_right _ (Finset.mem_image_of_mem g
    (Finset.mem_univ _))⟩
  exact Nematic.qKernel_polar (ensemble_family (h _ (inPatch F))) ha f' g' c d

def avgPair (ω : State) (f : I → Cell) (g : J → Cell) :=
  (∑ i, ∑ j, tensor ω (f i) (g j)) / (Fintype.card I * (Fintype.card J : ℝ))

theorem avgPair_eq (ω : State) (f : I → Cell) (g : J → Cell) :
    avgPair ω f g = ∑ a : C, ∑ b : C,
      ((Fintype.card I : ℝ)⁻¹ * (Fintype.card J : ℝ)⁻¹ * qKernel ω (quad a b) f g) := by
  simp only [avgPair,tensor,qKernel,div_eq_inv_mul,mul_inv,Finset.mul_sum]
  simp_rw [Finset.sum_comm (s := Finset.univ (α := J)) (t := Finset.univ (α := C))]
  simp_rw [Finset.sum_comm (s := Finset.univ (α := I)) (t := Finset.univ (α := C))]

theorem avgPair_pos {ω : State} (h : Local ω) (f : I → Cell) : 0 ≤ avgPair ω f f := by
  rw [avgPair_eq]
  exact Finset.sum_nonneg fun a _ => Finset.sum_nonneg fun b _ =>
    mul_nonneg (by positivity) (h.qKernel_pos (quad_hermitian a b) f)

theorem avgPair_polar {ω : State} (h : Local ω) (f : I → Cell) (g : J → Cell) :
    2*avgPair ω f g ≤ avgPair ω f f + avgPair ω g g := by
  simp only [avgPair_eq,Finset.mul_sum,← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro a _
  apply Finset.sum_le_sum
  intro b _
  simpa only [sq] using h.qKernel_polar (quad_hermitian a b) f g
    (Fintype.card I : ℝ)⁻¹ (Fintype.card J : ℝ)⁻¹

theorem window_map (ω : State) (f : I ↪ Cell) :
    window ω (Finset.univ.map f) = avgPair ω f f := by
  simp [window,avgPair,sq]

theorem window_eq (ω : State) (F : Finset Cell) :
    window ω F = avgPair ω (inPatch F) (inPatch F) := by
  rw [← window_map]
  have he : Finset.univ.map (inPatch F) = F := by
    ext x
    simp [inPatch]
  rw [he]

theorem window_nonneg {ω : State} (h : Local ω) (F : Finset Cell) : 0 ≤ window ω F := by
  rw [window_eq]
  exact avgPair_pos h _

theorem bragg_nonneg {ω : State} (h : Local ω) : 0 ≤ bragg ω :=
  le_csInf ⟨_,square 0,square_nonempty 0,rfl⟩ (by rintro _ ⟨F,_,rfl⟩; exact window_nonneg h _)

theorem bragg_le {ω : State} (h : Local ω) {F : Finset Cell} (hF : F.Nonempty) :
    bragg ω ≤ window ω F := by
  unfold bragg
  refine csInf_le ?_ ⟨F,hF,rfl⟩
  exact ⟨0,by rintro _ ⟨G,_,rfl⟩; exact window_nonneg h G⟩

theorem TI.tensor_shift {ω : State} (h : TI ω) (z x y : Cell) :
    tensor ω (z+x) (z+y) = tensor ω x y := by
  have he (A B : Mat) : two ω (z+x) (z+y) A B = two ω x y A B := by
    rw [← two_pull (z+·) ω x y,show (fun w => ω (relabel (z+·) w)) = ω from funext (h.2 z)]
  simp only [tensor,he]

theorem TI.tensor_diff {ω : State} (h : TI ω) (x y : Cell) :
    tensor ω x y = tensor ω 0 (y-x) := by
  simpa using h.tensor_shift x 0 (y-x)

def twoBound (A B : Mat) := ∑ i : Ind, ∑ j : Ind, ‖A i.1 i.2 * B j.1 j.2‖

omit [Fintype X] in
theorem two_bound {ω : Table X} (h : Local ω) (x y : X) (A B : Mat) :
    ‖two ω x y A B‖ ≤ twoBound A B := by
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ =>
    (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ => ?_))
  rw [norm_mul]
  exact mul_le_of_le_one_right (norm_nonneg _) (h.bound _)

def tensorBound := ∑ a : C, ∑ b : C, twoBound (quad a b) (quad a b)

theorem tensor_bound {ω : State} (h : Local ω) (x y : Cell) :
    |tensor ω x y| ≤ tensorBound := by
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun a _ =>
    (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun b _ => ?_))
  exact (Complex.abs_re_le_norm _).trans (two_bound h _ _ _ _)

end Kernel

end Nematic
