module

public import Nematic.Measure

/-!
# Packing local protocols and taking the thermodynamic limit first
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace Nematic


variable {X : Type} [Fintype X] {J K : ℝ} {A : Mat} {ω : State} {p : X ↪ Cell}
  {F : Bonds X} {D : Instrument X} {r n : ℕ}

/-- Every bond meeting an active vertex is kept, in its positive coordinate direction. -/
structure Neighborhood (p : X ↪ Cell) (F : Bonds X) (active : X → Prop) : Prop where
  edges : ∀ e ∈ F, ∃ a, p e.2 = p e.1 + step a
  all : ∀ x, active x → ∀ a, (∃ y, (x,y) ∈ F ∧ p y = p x + step a) ∧
    ∃ z, (z,x) ∈ F ∧ p x = p z + step a

def place (hp : ∀ x, Inside r (p x)) (i : Site n) : X ↪ Site (packedL r n) :=
  ⟨fun x => locate r i (p x),fun x y h => p.injective (locate_unique (hp x) (hp y) h).2⟩

omit [Fintype X] in
theorem place_disjoint (hp : ∀ x, Inside r (p x)) (i j : Site n)
    (hne : i ≠ j) (x y : X) : place hp i x ≠ place hp j y :=
  fun e => hne (locate_unique (hp x) (hp y) e).1

omit [Fintype X] in
theorem place_pull (hp : ∀ x, Inside r (p x)) (i : Site n) (h : TI ω) :
    pull (place hp i) (restrictBox _ ω) = pull p ω := by
  funext w
  change ω (relabel (liftSite _) (relabel (place hp i) w)) = ω (relabel p w)
  conv_rhs => rw [← h.2 (origin r i)]
  have he (x : X) : liftSite _ (place hp i x) = origin r i + p x := lift_locate i (hp x)
  simp [relabel,List.map_map,Function.comp_def,he]

omit [Fintype X] in
theorem place_edge (hp : ∀ x, Inside r (p x)) (i : Site n) {x y : X} {a : Bool}
    (he : p y = p x + step a) :
    place hp i y = place hp i x + project _ (step a) := by
  change project _ (origin r i + p y) = project _ (origin r i + p x) + _
  rw [he,← add_assoc,project_add]

theorem place_fits {S : X → Prop} (hp : ∀ x, Inside r (p x)) (i : Site n)
    (hf : Neighborhood p F S) (hq : ∀ x, ¬ S x → D.Quiet x) :
    D.Fits F (torus _).edges (place hp i) := by
  constructor
  · intro e he
    obtain ⟨z,hz,rfl⟩ := Finset.mem_map.mp he
    obtain ⟨a,ha⟩ := hf.edges z hz
    exact Finset.mem_image.mpr ⟨(place hp i z.1,a),Finset.mem_univ _,
      Prod.ext rfl (place_edge hp i ha).symm⟩
  intro e he h
  obtain ⟨⟨y,a⟩,_,rfl⟩ := Finset.mem_image.mp he
  have hq' (z : Site (packedL r n)) (hz : ∀ x, place hp i x = z → ¬ S x) :
      (D.lift (place hp i)).Quiet z := by
    by_cases hs : ∃ x, place hp i x = z
    · obtain ⟨x,rfl⟩ := hs
      exact Instrument.quiet_in _ (hq x (hz x rfl))
    exact D.quiet_out _ _ (not_exists.mp hs)
  refine ⟨hq' y ?_,hq' (y + project _ (step a)) ?_⟩
  · intro x hx hs
    obtain ⟨z,hz,he⟩ := (hf.all x hs a).1
    apply h
    exact Finset.mem_map.mpr ⟨(x,z),hz,Prod.ext hx ((place_edge hp i he).trans (by rw [hx]))⟩
  · intro x hx hs
    obtain ⟨z,hz,he⟩ := (hf.all x hs a).2
    apply h
    exact Finset.mem_map.mpr ⟨(z,x),hz,Prod.ext
      (add_right_cancel ((place_edge hp i he).symm.trans hx)) hx⟩

theorem Minimizes.measure (h : Minimizes J K ω) (ht : 0 ≤ K+2*J) (hu : 0 ≤ -J)
    (ha : ∀ i j, (A i j).im = 0) {S : X → Prop} (hf : Neighborhood p F S)
    (hq : ∀ x, ¬ S x → D.Quiet x) :
    D.profit J K F (pull p ω) A ≤ 0 := by
  obtain ⟨r,hr⟩ := inside_region (Finset.univ.image p)
  have hp (x) : Inside r (p x) := hr _ (Finset.mem_image.mpr ⟨x,Finset.mem_univ _,rfl⟩)
  apply neg_nonneg.mp
  apply h.each r
  intro n
  have hm : Rep (restrictBox (packedL r n) ω) := ensemble_family (h.1.1 _ _)
  have he := Instrument.batch (packedL_even r n) ht hu ha (place hp)
    (fun i => place_fits hp i hf hq) (place_disjoint hp) Finset.univ _ hm 0
    (fun _ _ _ => rfl)
  simp only [income_zero,fun i => place_pull hp i h.1,Finset.sum_const,Finset.card_univ,
    nsmul_eq_mul] at he
  have heq : restrictBox (packedL r n) ω [] = ω [] := rfl
  rw [heq] at he
  unfold deficit
  unfold volume at he ⊢
  linarith! only [he]

end Nematic
