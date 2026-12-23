module

public import Nematic.BondMoment

/-!
# Local infrared bound for the full tensor, without rotational invariance
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace Nematic


variable {X : Type} [Fintype X] {J K : ℝ} {E : Bonds X} {m : Table X}
  {p : X ↪ Cell} {ω : State}

theorem Minimizes.frame_bound (h : Minimizes J K ω) (ht : 0 ≤ K+2*J) (hu : 0 ≤ -J)
    {S : X → Prop} (hf : Neighborhood p E S) (f v : X → ℝ)
    (hq : ∀ x, ¬ S x → f x = 0 ∧ v x = 0) :
    4*K * responseForm E (pull p ω) f v ≤ K * dirichlet E v +
      3 * ∑ e ∈ E, bondMoment J K (pull p ω) f e.1 e.2 := by
  have he (a b : C) := h.first_moment ht hu (quad_real a b) hf v (smear f (quad a b))
    (fun x hx => ⟨(hq x hx).2,smear_local (hq x hx).1 _⟩)
  have hh := Finset.sum_le_sum (s := Finset.univ) fun a _ =>
    Finset.sum_le_sum (s := Finset.univ) fun b _ => he a b
  simp only [← Finset.mul_sum,Finset.sum_sub_distrib,← Finset.sum_mul,← Finset.sum_div,
    frame_size,frame_source (h.1.1.rep p),frame_total (m := pull p ω) (h.1.1 _ p) hf.simple] at hh
  linarith only [hh]

theorem smeared_pos {A : Mat} (ha : Aᴴ = A) (hm : Rep m) (f : X → ℝ) :
    0 ≤ ∑ x, ∑ y, f x * f y * (two m x y A A).re := by
  have hh := hm.square (smear f A)
  rw [smear_herm _ ha] at hh
  simp only [smear,Finset.sum_mul] at hh
  simp only [Finset.mul_sum,Matrix.smul_mul,Matrix.mul_smul,moment_sum,moment_smul,
    Complex.re_sum,Complex.re_ofReal_mul,put_pair m hm] at hh
  simp only [mul_assoc,mul_left_comm] at hh ⊢
  exact hh

theorem qCorr_pos (hm : Rep m) (f : X → ℝ) :
    0 ≤ ∑ x, ∑ y, f x * f y * qCorr m x y := by
  have hh := Finset.sum_nonneg (s := Finset.univ) fun a _ =>
    Finset.sum_nonneg (s := Finset.univ) fun b _ => smeared_pos (quad_hermitian a b) hm f
  simp_rw [Finset.sum_comm (s := (Finset.univ : Finset C)) (t := (Finset.univ : Finset X))] at hh
  simp only [← Finset.mul_sum] at hh
  simpa only [qCorr,← mul_div_assoc,← Finset.sum_div] using div_nonneg hh (show (0:ℝ) ≤ 20 by norm_num)

theorem qCorr_even (h : TI ω) (x : Cell) : qCorr ω 0 (-x) = qCorr ω 0 x := by
  have he : qCorr ω x 0 = qCorr ω 0 x := qCorr_symm
    (h.1.rep (inPatch {x,0})) ⟨x,by simp⟩ ⟨0,by simp⟩
  rwa [h.qdiff x 0,zero_sub] at he

end Nematic
