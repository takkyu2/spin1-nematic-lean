module

public import Nematic.Dipole

/-!
# Joint approximate eigenvalues of the central matrix
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace Nematic


variable {V X : Type} [Fintype X] {M : Joint V}

/-- Uniform separation of an excluded value from the compact set of axes. -/
def distanceSquare (r : Ind → ℂ) (p : ℝ) (n : C → ℝ) :=
  ∑ i, ‖axis p n i - r i‖ ^ 2

set_option maxHeartbeats 900000 in
theorem away_from_axes (r : Ind → ℂ) (h :
    ¬ ∃ (p : ℝ) (n : C → ℝ), p ∈ Set.Icc (0:ℝ) 1 ∧ (∑ i, n i ^ 2) = 1 ∧ r = axis p n) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ (p : ℝ) (n : C → ℝ), p ∈ Set.Icc (0:ℝ) 1 →
      (∑ i, n i ^ 2) = 1 → δ ≤ distanceSquare r p n := by
  let A : Set (ℝ × (C → ℝ)) :=
    {z | z.1 ∈ Set.Icc (0:ℝ) 1 ∧ (∑ i, z.2 i ^ 2) = 1}
  have hA : IsCompact A := by
    refine ((isCompact_Icc (a:=(0:ℝ)) (b:=1)).prod
      (isCompact_Icc (a:=(-1:C → ℝ)) (b:=1))).of_isClosed_subset ?_ ?_
    · exact (isClosed_Icc.preimage continuous_fst).inter
        (isClosed_eq (by fun_prop) continuous_const)
    rintro ⟨p,n⟩ ⟨hp,hn⟩
    change (∑ i, n i ^ 2) = 1 at hn
    have hb (i : C) : |n i| ≤ 1 := by
      have hz : n i ^ 2 ≤ 1 := hn ▸ Finset.single_le_sum
        (f:=fun j => n j ^ 2) (fun j _ => sq_nonneg _) (Finset.mem_univ i)
      exact abs_le.mpr ⟨by nlinarith only [hz],by nlinarith only [hz]⟩
    exact ⟨hp,fun i => (abs_le.mp (hb i)).1,fun i => (abs_le.mp (hb i)).2⟩
  let F (z : ℝ × (C → ℝ)) := distanceSquare r z.1 z.2
  have hc : Continuous F := by
    unfold F distanceSquare
    apply continuous_finsetSum
    intro i _
    unfold axis
    split <;> fun_prop
  by_cases he : A.Nonempty
  · obtain ⟨⟨p,n⟩,⟨hp,hn⟩,hmin⟩ := hA.exists_isMinOn he hc.continuousOn
    refine ⟨distanceSquare r p n,?_,fun q m hq hm => (isMinOn_iff.mp hmin) (q,m) ⟨hq,hm⟩⟩
    by_contra! hz
    refine h ⟨p,n,hp,hn,funext fun i => ?_⟩
    have hx : ‖axis p n i-r i‖ ^ 2 ≤ 0 :=
      (Finset.single_le_sum (f:=fun i => ‖axis p n i-r i‖ ^ 2)
        (fun j _ => sq_nonneg _) (Finset.mem_univ i)).trans hz
    exact (sub_eq_zero.mp (norm_eq_zero.mp (by nlinarith only [hx]))).symm
  exact ⟨1,one_pos,fun p n hp hn => False.elim (he ⟨(p,n),hp,hn⟩)⟩

theorem on_axis (η : Table V) (h : Local η) (p : ℝ) (n : C → ℝ)
    (he : ∀ w l, M w l = η w * (l.map (axis p n)).prod) (f : X ↪ V) (D : Op X) :
    ∃ z : ℝ, 0 ≤ z ∧ ∀ l, tested M f D l = z * (l.map (axis p n)).prod := by
  let ρ : Table X := fun w => η (relabel f w)
  obtain ⟨ψ,hψ⟩ := ensemble_family (h X f)
  refine ⟨∑ i, mass (D *ᵥ ψ i),Finset.sum_nonneg (fun _ _ => mass_nonneg _),fun l => ?_⟩
  have hx : moment ρ (Dᴴ * D) = (↑(∑ i, mass (D *ᵥ ψ i)):ℂ) := by
    rw [show ρ = family ψ from hψ,moment_family]
    simp only [ev_square,Complex.ofReal_sum]
  rw [← hx]
  simp only [tested,he,moment,matrixWord,matrixList,ρ,Finset.sum_mul,mul_assoc]
  rfl

theorem residual_axis (p : ℝ) (n : C → ℝ) (r : Ind → ℂ) (z : ℝ) :
    residual (fun l => z * (l.map (axis p n)).prod) r = z * distanceSquare r p n := by
  rw [residual,distanceSquare,Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  have hb : axis p n i.swap = axis p n i := axis_symm p n i.2 i.1
  have ha : (axis p n i).im = 0 := Complex.ofReal_im _
  simp only [List.map_cons,List.map_nil,List.prod_cons,List.prod_nil,mul_one,hb,
    Complex.sub_re,Complex.mul_re,Complex.add_re,Complex.conj_re,Complex.conj_im,
    Complex.ofReal_re,Complex.ofReal_im,Complex.mul_im,← Complex.normSq_eq_norm_sq,
    Complex.normSq_apply,Complex.sub_im,ha]
  ring

theorem tested_mix (P Q : Joint V) (f : X ↪ V) (D : Op X) (a b : ℝ) :
    tested (a • P + b • Q) f D = a • tested P f D + b • tested Q f D := by
  funext l
  simp only [tested,Pi.add_apply,Pi.smul_apply,Finset.smul_sum,
    mul_add,mul_smul_comm,Finset.sum_add_distrib]

theorem residual_mix (u v : List Ind → ℂ) (a b : ℝ) (r : Ind → ℂ) :
    residual (a • u + b • v) r = a * residual u r + b * residual v r := by
  rw [residual,residual,residual,Finset.mul_sum,Finset.mul_sum,← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [Pi.add_apply,Pi.smul_apply,Complex.real_smul,Complex.sub_re,Complex.mul_re,
    Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im,Complex.add_re,Complex.add_im]
  ring

theorem continuous_tested (f : X ↪ V) (D : Op X) :
    Continuous (fun P : Joint V => tested P f D) := by
  apply continuous_pi
  intro l
  simp only [tested]
  fun_prop

theorem continuous_residual (r : Ind → ℂ) :
    Continuous (fun u : List Ind → ℂ => residual u r) := by
  unfold residual
  fun_prop

theorem Uniaxial.separated (h : Uniaxial M) (r : Ind → ℂ) (δ : ℝ)
    (hd : ∀ (p : ℝ) (n : C → ℝ), p ∈ Set.Icc (0:ℝ) 1 →
      (∑ i, n i ^ 2) = 1 → δ ≤ distanceSquare r p n)
    (f : X ↪ V) (D : Op X) :
    δ * (tested M f D []).re ≤ residual (tested M f D) r := by
  have hc := continuous_tested f D
  refine closedConvexHull_min (t := {P : Joint V |
    δ * (tested P f D []).re ≤ residual (tested P f D) r}) ?_ ?_
    (isClosed_le (continuous_const.mul (Complex.continuous_re.comp ((continuous_apply []).comp hc)))
      ((continuous_residual r).comp hc)) h
  · rintro P ⟨η,p,n,hη,hp,hn,he⟩
    obtain ⟨z,hz,hu⟩ := on_axis η hη p n he f D
    simp only [Set.mem_ofPred_eq,funext hu,residual_axis,List.map_nil,List.prod_nil,mul_one,
      Complex.ofReal_re]
    rw [mul_comm]
    exact mul_le_mul_of_nonneg_left (hd p n hp hn) hz
  intro P hP Q hQ a b ha hb _
  simp only [Set.mem_ofPred_eq,tested_mix,Pi.add_apply,Pi.smul_apply,Complex.add_re,
    Complex.real_smul,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero,
    residual_mix] at *
  linarith only [mul_le_mul_of_nonneg_left hP ha,mul_le_mul_of_nonneg_left hQ hb]

theorem Uniaxial.value_axis (h : Uniaxial M) (r : Ind → ℂ) (hr : ApproxValue M r) :
    ∃ (p : ℝ) (n : C → ℝ), p ∈ Set.Icc (0:ℝ) 1 ∧ (∑ i, n i ^ 2) = 1 ∧ r = axis p n := by
  by_contra hn
  obtain ⟨δ,hδ,hd⟩ := away_from_axes r hn
  obtain ⟨X,hX,f,D,hz,ht⟩ := hr δ hδ
  have hh := h.separated r δ hd f D
  rw [hz,Complex.one_re,mul_one] at hh
  exact (not_lt_of_ge hh) ht

end Nematic
