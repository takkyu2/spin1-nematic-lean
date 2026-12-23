module

public import Nematic.Walk

/-!
# Connected paths, pair conversions and three-site cycles
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace Nematic


variable {V X : Type} {B : ℕ → Box V} {G : SimpleGraph V} {m : Samples B}
  {x y z : V}

structure Aligned (G : SimpleGraph V) (m : Samples B) : Prop where
  normal : Normal m
  separate : ∀ x y : V, x ≠ y → ∀ᶠ n in atTop, (B n).p x ≠ (B n).p y
  step : ∀ ⦃x y⦄, G.Adj x y → ∀ u, headPair u ≠ tailPair u → Walk m (shifts B x y u)

def flipSites (B : ℕ → Box V) (x y : V) : PermSeq B :=
  fun n => actConfig (Equiv.swap ((B n).p x) ((B n).p y))

theorem swap_if_eq {X : Type} [DecidableEq X] (σ : Config X) {x y : X} (h : σ x = σ y) :
    σ ∘ Equiv.swap x y = σ := by
  funext z
  by_cases hx : z = x
  · subst z; simpa using h.symm
  by_cases hy : z = y
  · subst z; simpa using h
  simp [Equiv.swap_apply_of_ne_of_ne hx hy]

theorem change_swap {i j : X} (h : i ≠ j) (σ : Config X) :
    change i j (false,σ i,σ j) σ = σ ∘ Equiv.swap i j := by
  let f := pairEmb h
  have hm : σ ∘ f = headPair (false,σ i,σ j) := (match_domino σ f _ _).mpr ⟨rfl,rfl⟩
  rw [change,dite_eq_left h,exchange,interchange_of_eq _ _ _ hm]
  change patch f σ (domino (σ j) (σ i)) = _
  exact (patch_domino σ f _ _).trans (swap_of_bits h σ).symm

theorem Aligned.adjacent (h : Aligned G m) (he : G.Adj x y) : Walk m (flipSites B x y) := by
  let T (i : Ind) : PermSeq B := if i.1 = i.2 then fun _ => Equiv.refl _
    else shifts B x y (false,i)
  apply Walk.cover h.normal T
  · intro i
    unfold T
    split
    · exact walk_id h.normal
    · rename_i hi
      apply h.step he
      intro hs
      exact hi (congrFun hs false)
  filter_upwards [h.separate x y he.ne] with n hn
  intro σ
  refine ⟨(σ ((B n).p x),σ ((B n).p y)),?_⟩
  change σ ∘ Equiv.swap ((B n).p x) ((B n).p y) = _
  by_cases ha : σ ((B n).p x) = σ ((B n).p y)
  · simp only [T,ite_eq_left ha,Equiv.refl_apply]
    exact swap_if_eq σ ha
  · simp only [T,ite_eq_right ha]
    exact (change_swap hn σ).symm

theorem swap_chain {i j k : X} (hij : i ≠ j) (hjk : j ≠ k) (hik : i ≠ k) :
    ((actConfig (Equiv.swap i j)).trans (actConfig (Equiv.swap j k))).trans
      (actConfig (Equiv.swap i j)) = actConfig (Equiv.swap i k) := by
  apply Equiv.ext; intro σ; funext a
  change σ (Equiv.swap i j (Equiv.swap j k (Equiv.swap i j a))) = σ (Equiv.swap i k a)
  by_cases hi : a = i
  · subst a
    simp [Equiv.swap_apply_of_ne_of_ne (Ne.symm hik) (Ne.symm hjk)]
  by_cases hj : a = j
  · subst a
    simp [Equiv.swap_apply_of_ne_of_ne hij hik,Equiv.swap_apply_of_ne_of_ne (Ne.symm hij) hjk]
  by_cases hk : a = k
  · subst a
    simp [Equiv.swap_apply_of_ne_of_ne (Ne.symm hik) (Ne.symm hjk)]
  simp [Equiv.swap_apply_of_ne_of_ne hi hj,Equiv.swap_apply_of_ne_of_ne hj hk,
    Equiv.swap_apply_of_ne_of_ne hi hk]

theorem Aligned.flip (h : Aligned G m) (hc : G.Connected) (x y : V) :
    Walk m (flipSites B x y) := by
  have hr := (SimpleGraph.reachable_iff_reflTransGen x y).mp (hc x y)
  induction hr with
  | refl =>
    apply (walk_id h.normal).congr
    exact Eventually.of_forall fun n => by
      apply Equiv.ext; intro σ; funext a
      change σ a = σ (Equiv.swap ((B n).p x) ((B n).p x) a)
      simp
  | @tail y z _ hyz ih =>
    by_cases he : x = y
    · subst y; exact h.adjacent hyz
    by_cases hx : x = z
    · subst z
      apply (walk_id h.normal).congr
      exact Eventually.of_forall fun n => by
        apply Equiv.ext; intro σ; funext a
        change σ a = σ (Equiv.swap ((B n).p x) ((B n).p x) a)
        simp
    apply (Walk.trans h.normal (Walk.trans h.normal ih (h.adjacent hyz)) ih).congr
    filter_upwards [h.separate _ _ he,h.separate _ _ hyz.ne,h.separate _ _ hx] with n hn hk hl
    exact swap_chain hn hk hl

theorem Aligned.neighbor (hc : G.Connected) (hxy : x ≠ y) : ∃ z, G.Adj x z := by
  obtain ⟨p⟩ := hc x y
  cases p with
  | nil => contradiction
  | cons h _ => exact ⟨_,h⟩

theorem repaint {i j k : X} (hij : i ≠ j) (hik : i ≠ k) (σ : Config X)
    {a b : C} (hi : σ i = a) (hj : σ j = a) :
    (change i k (true,a,b) (σ ∘ Equiv.swap j k)) ∘ Equiv.swap j k =
      Function.update (Function.update σ i b) j b := by
  let f := pairEmb hik
  let τ := σ ∘ Equiv.swap j k
  have hm : τ ∘ f = headPair (true,a,b) := by
    refine (match_domino τ f _ _).mpr ?_
    simp [τ,f,Equiv.swap_apply_of_ne_of_ne hij hik,hi,hj]
  rw [change,dite_eq_left hik,exchange,interchange_of_eq _ _ _ hm]
  change patch f τ (domino b b) ∘ Equiv.swap j k = _
  rw [patch_domino]
  simp only [f,pairEmb_false,pairEmb_true]
  funext q
  by_cases hq : q = j
  · subst q; simp
  by_cases hr : q = i
  · subst q; simp [hij,hik,Equiv.swap_apply_of_ne_of_ne hij hik]
  have hk : Equiv.swap j k q ≠ k := fun e => hq ((Equiv.swap j k).injective
    (e.trans (Equiv.swap_apply_left j k).symm))
  have hl : Equiv.swap j k q ≠ i := fun e => hr ((Equiv.swap j k).injective
    (e.trans (Equiv.swap_apply_of_ne_of_ne hij hik).symm))
  simp [τ,Function.update_of_ne hq,Function.update_of_ne hr,
    Function.update_of_ne hk,Function.update_of_ne hl]

theorem cycle_shift {i j k : X} (hi : i ≠ j) (hj : j ≠ k) (hk : i ≠ k) (σ : Config X) :
    (σ ∘ Equiv.swap i j) ∘ Equiv.swap j k =
      Function.update (Function.update (Function.update σ i (σ j)) j (σ k)) k (σ i) := by
  funext q
  by_cases hq : q = i
  · subst q; simp [Equiv.swap_apply_of_ne_of_ne hi hk,hi,hk]
  by_cases hr : q = j
  · subst q; simp [Equiv.swap_apply_of_ne_of_ne (Ne.symm hk) (Ne.symm hj),hj]
  by_cases ht : q = k
  · subst q; simp
  simp [Function.update_of_ne hq,Function.update_of_ne hr,Function.update_of_ne ht,
    Equiv.swap_apply_of_ne_of_ne hq hr,Equiv.swap_apply_of_ne_of_ne hr ht]

end Nematic
