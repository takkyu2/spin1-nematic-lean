module

public import Nematic.Axis
public import Mathlib.Basic.Denumerable

/-!
# Induced finite exhaustions with the same degree bound
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace Nematic


namespace Exhaust

variable {V : Type} {G : SimpleGraph V} {d : ℕ} (e : V ≃ ℕ)

def vertex (n : ℕ) (a : Fin (n+1)) : V := e.symm a.val

theorem inj (n : ℕ) : Function.Injective (vertex e n) :=
  fun _ _ h => Fin.ext (e.symm.injective h)

abbrev induced (G : SimpleGraph V) (n : ℕ) : Box V where
  X := Fin (n+1)
  finite := inferInstance
  p := fun x => ⟨min (e x) n, Nat.lt_succ_of_le (min_le_right _ _)⟩
  edges := Finset.univ.filter fun a =>
    a.1 < a.2 ∧ G.Adj (vertex e n a.1) (vertex e n a.2)

theorem edge {n : ℕ} (a : Fin (n+1) × Fin (n+1)) :
    a ∈ (induced e G n).edges ↔
      a.1 < a.2 ∧ G.Adj (vertex e n a.1) (vertex e n a.2) := by
  simp only [induced,Finset.mem_filter,Finset.mem_univ,true_and]

theorem order (n : ℕ) : Simple (induced e G n).edges := by
  intro a ha
  have h := ((edge e a).mp ha).1
  exact ⟨ne_of_lt h,fun hb => (not_lt_of_ge h.le) ((edge e _).mp hb).1⟩

theorem degree (hd : ∀ x (s : Finset V), (∀ y ∈ s, G.Adj x y) → s.card ≤ d)
    (n : ℕ) (a : Fin (n+1)) :
    (incident (induced e G n).edges a).card ≤ d := by
  let F := incident (induced e G n).edges a
  let other (p : Fin (n+1) × Fin (n+1)) := if p.1 = a then p.2 else p.1
  let f := vertex e n ∘ other
  have hs (p) (hp : p ∈ F) :
      (p = (a,other p) ∧ a < other p) ∨ (p = (other p,a) ∧ other p < a) := by
    obtain ⟨hp,he⟩ := mem_incident.mp hp
    have hl := ((edge e p).mp hp).1
    rcases p with ⟨u,v⟩
    change u = a ∨ v = a at he
    change u < v at hl
    rcases he with rfl|rfl
    · exact Or.inl (by simp [other,hl])
    · exact Or.inr (by simp [other,ne_of_lt hl,hl])
  have hi : Set.InjOn f F := by
    intro p hp q hq h
    have he : other p = other q := inj e n h
    have hq' := hs q hq
    rw [← he] at hq'
    rcases hs p hp with ⟨h₁,t₁⟩|⟨h₁,t₁⟩ <;> rcases hq' with ⟨h₂,t₂⟩|⟨h₂,t₂⟩
    · exact h₁.trans h₂.symm
    · exact (lt_asymm t₁ t₂).elim
    · exact (lt_asymm t₁ t₂).elim
    · exact h₁.trans h₂.symm
  change F.card ≤ d
  rw [← Finset.card_image_of_injOn hi]
  apply hd (vertex e n a)
  intro y hy
  obtain ⟨p,hp,rfl⟩ := Finset.mem_image.mp hy
  have h := ((edge e p).mp (mem_incident.mp hp).1).2
  rcases hs p hp with ⟨he,_⟩|⟨he,_⟩
  · rw [he] at h
    exact h
  · rw [he] at h
    exact h.symm

theorem approx (hd : ∀ x (s : Finset V), (∀ y ∈ s, G.Adj x y) → s.card ≤ d) :
    Approximates G (induced e G) := by
  have hh (x : V) : ∀ᶠ n in atTop, vertex e n ((induced e G n).p x) = x := by
    filter_upwards [eventually_ge_atTop (e x)] with n hn
    change e.symm (min (e x) n) = x
    rw [min_eq_left hn,e.symm_apply_apply]
  refine ⟨order e,?_,?_,d,fun x => Eventually.of_forall fun n => degree e hd _ _⟩
  · intro x y
    filter_upwards [hh x,hh y] with n hx hy he
    exact hx.symm.trans ((congrArg (vertex e n) he).trans hy)
  · intro x y hxy
    filter_upwards [hh x,hh y] with n hx hy
    have ht : G.Adj (vertex e n ((induced e G n).p x))
        (vertex e n ((induced e G n).p y)) := by rwa [hx,hy]
    rcases lt_or_gt_of_ne (show (induced e G n).p x ≠ (induced e G n).p y from
      fun h => ht.ne (congrArg (vertex e n) h)) with h|h
    · exact Or.inl ((edge e _).mpr ⟨h,ht⟩)
    · exact Or.inr ((edge e _).mpr ⟨h,ht.symm⟩)

theorem exists_boxes [Infinite V] (hg : G.Connected)
    (hd : ∀ x (s : Finset V), (∀ y ∈ s, G.Adj x y) → s.card ≤ d) (J K : ℝ) :
    ∃ (B : ℕ → Box V) (ω : Table V), Approximates G B ∧ Limit J K B ω ∧ Local ω := by
  have hc (x : V) : {y | G.Adj x y}.Finite := by
    by_contra h
    obtain ⟨F,hf,he⟩ := Set.Infinite.exists_subset_card_eq h (d+1)
    have hle := hd x F (fun _ hy => hf hy)
    omega
  let _ := countable_of_finite_neighbors hg hc
  obtain ⟨f⟩ : Nonempty (V ≃ ℕ) := nonempty_equiv_of_countable
  obtain ⟨u,ω,hu,hw⟩ := exists_limit J K (induced f G)
  have ha := approx_subseq (approx f hd) hu.tendsto_atTop
  exact ⟨_,ω,ha,hw,low_local (hw.low ha)⟩

end Exhaust
end Nematic
