module

public import Nematic.Translation

/-!
# Dipole selection for every invariant energy-density minimizer
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace Nematic


variable {J K k δ : ℝ} {ω η : State} {r n : ℕ} {F : Finset Cell}
  {R : RMat} {w : Word Cell} {U : Ultrafilter Cell}

theorem penalty_local (h : Interior J K) (hp : Penalty J K w δ k F)
    (hd : 0 < δ) (hk : 0 < k) (hr : ∀ x ∈ F ∪ sites w, Inside r x)
    (hR : Frame R) (hω : Local ω) (s : Finset (Site n)) :
    0 ≤ deficit J K (packedL r n) ω +
      ∑ i ∈ s, shiftedTest R (origin r i) w δ k ω := by
  have hm : restrictBox (packedL r n) ω ∈ ensembles _ := hω _ _
  have he := packed_penalty h hp hd hk (fun x hx => hr x (Finset.mem_union_left _ hx))
    (turn_normal hR hm) s
  have hw (x) (hx : x ∈ sites w) := hr x (Finset.mem_union_right _ hx)
  simpa only [turn_score hR,packed_read _ _ _ hw,deficit,shiftedTest,hω.unit,
    Complex.one_re,mul_one] using he

theorem penalty_valid (h : Interior J K) (hp : Penalty J K w δ k F)
    (hd : 0 < δ) (hk : 0 < k) (hr : ∀ x ∈ F ∪ sites w, Inside r x)
    (hR : Frame R) (hω : Valid ω) (s : Finset (Site n)) :
    0 ≤ deficit J K (packedL r n) ω +
      ∑ i ∈ s, shiftedTest R (origin r i) w δ k ω := by
  rcases hω.weight.2.eq_or_lt with he|he
  · have hz := hω.zero he.symm
    have hu : ω = (0 : ℝ) • ω := by simp [hz]
    rw [hu,deficit_scale]
    simp only [test_scale,zero_mul,Finset.sum_const_zero,zero_add,le_refl]
  have ht := penalty_local h hp hd hk hr hR (hω.normalize he) s
  simp only [deficit_scale,test_scale,← Finset.mul_sum,← mul_add] at ht
  exact nonneg_of_mul_nonneg_right ht (inv_pos.mpr he)

theorem Minimizes.sign (hm : Minimizes J K ω) (h : Interior J K)
    (hη : η ∈ selected ω) (hR : Frame R) (hw : Routed w) :
    0 ≤ (turn R η w).re := by
  by_contra! he
  let δ := -(turn R η w).re / 2
  have hd : 0 < δ := by unfold δ; linarith
  obtain ⟨F,k,hk,hp⟩ := uniform_penalty h hw hd
  obtain ⟨r,hr⟩ := inside_region (F ∪ sites w)
  obtain ⟨hl,T,t,hT,ht,hv⟩ := hη
  have hb : 0 ≤ t * (k * (δ + (turn R η w).re)) := by
    apply hm.each r
    intro n
    have hh := select_finset (Finset.univ : Finset (Site n))
      (deficit_add J K (packedL r n)) (fun i => test_add R (origin r i) w δ k)
      (fun i => hT.translate (origin r i))
      (fun _ hξ s _ => penalty_valid h hp hd hk hr hR hξ s) hm.1.1.valid
    simp only [hm.1.translated_value hv,test_scale,test_slide _ _ _ _ _ hl,
      Finset.sum_const,Finset.card_univ,nsmul_eq_mul] at hh
    exact hh
  have hz := nonneg_of_mul_nonneg_right (nonneg_of_mul_nonneg_right hb ht) hk
  unfold δ at hz
  linarith

theorem Minimizes.signed (hm : Minimizes J K ω) (h : Interior J K)
    (hη : η ∈ selected ω) : Signed η :=
  ⟨hη.1,fun _ hr => ⟨fun _ _ he a b => hm.sign h hη hr (route_pair he a b),
    fun _ _ _ he hf hg a b c => hm.sign h hη hr (route_cycle he hf hg a b c)⟩⟩

theorem Minimizes.axis (hm : Minimizes J K ω) (h : Interior J K)
    (hu : Escapes U) : Uniaxial (remote U ω) :=
  selected_axis hm.1.1 (fun _ => hm.signed h) hu

theorem Minimizes.dipole (hm : Minimizes J K ω) (h : Interior J K) : NoDipole ω :=
  no_dipole hm.1.1 (fun _ => hm.axis h)

theorem Minimizes.pair_zero (hm : Minimizes J K ω) (h : Interior J K) (x : Cell) (a b : C) :
    Tendsto (fun y => two ω x y (spin a) (spin b)) cofinite (𝓝 0) :=
  no_spin_pair hm.1.1 (fun _ => hm.axis h) x _ b

end Nematic
