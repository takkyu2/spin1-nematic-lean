module

public import Nematic.Tilt
public import Nematic.Condition

/-!
# Joint uniaxial law for every escaping ultrafilter
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace Nematic


open Matrix

theorem Oriented.axis_form {P : Mat} (h : Oriented P) :
    ∃ (u : ℝ) (n : C → ℝ), u ∈ Set.Icc (0 : ℝ) 1 ∧ (∑ i, n i ^ 2) = 1 ∧
      ∀ i : Ind, P i.1 i.2 = axis u n i := by
  obtain ⟨R,v,hr,he⟩ := h.diagonalize
  obtain ⟨hv,ht,hp⟩ := h.eigenvalues hr he
  obtain ⟨r,u,hu,hf⟩ := hp.shape hv ht
  refine ⟨u,R r,hu,?_,?_⟩
  · simpa [sq] using hr.inv.contract r r
  have ho : P = liftR (Rᵀ * diagonal v * R) := by
    rw [← orbit_inv hr P,he,orbit_real,transpose_transpose]
  rintro ⟨i,j⟩
  have hs (k : C) : R k i * v k * R k j =
      (1-u)/3 * (R k i * R k j) + if k=r then u * R r i * R r j else 0 := by
    rw [hf k]
    by_cases h : k = r
    · subst k; rw [ite_eq_left rfl,ite_eq_left rfl]; ring
    rw [ite_eq_right h,ite_eq_right h]; ring
  rw [ho,liftR,map_apply,Matrix.mul_apply,axis]
  simp only [Matrix.mul_diagonal,transpose_apply,hs,Finset.sum_add_distrib,
    ← Finset.mul_sum,hr.contract]
  split <;> simp

variable {V : Type} {G : SimpleGraph V} {S : Set (Table V)} {ω : Table V}
  {U : Ultrafilter V} {J K : ℝ} {B : ℕ → Box V}

theorem stable_axis (h : Stable U S) (hs : ∀ η ∈ S, Signed η)
    (hu : Escapes U) (hw : ω ∈ S) : Uniaxial (remote U ω) := by
  have hl : ∀ η ∈ S, Local η := fun _ h => (hs _ h).1
  have hm : remote U ω ∈ slab U S := subset_closedConvexHull (s := remote U '' S) ⟨ω,hw,rfl⟩
  rw [← closure_convexHull_extremePoints (slab_compact hl U) convex_closedConvexHull] at hm
  apply closure_minimal (convexHull_min _ convex_closedConvexHull) isClosed_closedConvexHull hm
  intro M hM
  have hf := h.product hl hM
  obtain ⟨u,n,hu,hn,he⟩ := (oriented_center hs hM.1 hu hf).axis_form
  refine subset_closedConvexHull ⟨_,u,n,slab_local hl hM.1,hu,hn,?_⟩
  intro w l
  rw [hf w l]
  have hfun : (fun i => M [] [i]) = axis u n := funext fun i => he i
  rw [hfun]

theorem finite_neighbors (ha : Approximates G B) (x : V) : {y | G.Adj x y}.Finite := by
  obtain ⟨d,hd⟩ := ha.2.2.2
  by_contra h
  obtain ⟨F,hf,hc⟩ := Set.Infinite.exists_subset_card_eq h (2*d+2)
  have hq : ∀ᶠ n in atTop, ∀ y ∈ F, (B n).p y ∈ closeSet (B n).edges ((B n).p x) := by
    refine (eventually_all_finset F).mpr fun y hy => ?_
    filter_upwards [ha.2.2.1 x y (hf hy)] with n hn
    apply Finset.mem_insert_of_mem
    rcases hn with e|e
    · exact Finset.mem_union_right _ (Finset.mem_image.mpr
        ⟨_,mem_incident.mpr ⟨e,Or.inl rfl⟩,rfl⟩)
    · exact Finset.mem_union_left _ (Finset.mem_image.mpr
        ⟨_,mem_incident.mpr ⟨e,Or.inr rfl⟩,rfl⟩)
  obtain ⟨n,hi,hx,hq⟩ := ((approx_injOn ha F).and ((hd x).and hq)).exists
  have he : F.image (B n).p ⊆ closeSet (B n).edges ((B n).p x) :=
    Finset.image_subset_iff.mpr hq
  have hk := (Finset.card_le_card he).trans (close_card d hx)
  rw [Finset.card_image_of_injOn hi,hc] at hk
  omega

def shell (G : SimpleGraph V) (x : V) : ℕ → Set V
  | 0 => {x}
  | n+1 => ⋃ y ∈ shell G x n, {z | G.Adj y z}

theorem countable_of_finite_neighbors (hg : G.Connected)
    (hf : ∀ x, {y | G.Adj x y}.Finite) : Countable V := by
  obtain ⟨x⟩ := hg.nonempty
  have h (n) : (shell G x n).Countable := by
    induction n with
    | zero => exact Set.countable_singleton _
    | succ n ih => exact ih.biUnion fun y _ => (hf y).countable
  apply Set.countable_univ_iff.mp
  apply (Set.countable_iUnion h).mono
  intro y _
  rw [Set.mem_iUnion]
  have hr := (SimpleGraph.reachable_iff_reflTransGen _ _).mp (hg x y)
  induction hr with
  | refl => exact ⟨0,rfl⟩
  | @tail a b _ e ih =>
    obtain ⟨n,hn⟩ := ih (Set.mem_univ _)
    exact ⟨n+1,Set.mem_biUnion hn e⟩

theorem graph_countable (hg : G.Connected) (ha : Approximates G B) : Countable V :=
  countable_of_finite_neighbors hg (finite_neighbors ha)

theorem Limit.axis (hw : Limit J K B ω) (hg : G.Connected) (ha : Approximates G B)
    (hjk : Interior J K) (hu : Escapes U) : Uniaxial (remote U ω) := by
  let _ := graph_countable hg ha
  exact stable_axis (low_stable J K G hu) (fun _ => low_signed hjk hg) hu (hw.low ha)

end Nematic
