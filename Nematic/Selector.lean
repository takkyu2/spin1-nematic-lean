module

public import Nematic.Positive

/-!
# Positive maps dominated by the identity and simultaneous tests
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace Nematic


variable {V : Type} {ω η ξ : Table V} {U : Ultrafilter V} {A : Mat}

theorem Mirror.neg (h : Mirror A) : Mirror (-A) := by simp [Mirror,h.1,h.2]

theorem infinity_effect (h : Valid ω) (U : Ultrafilter V) (A : Mat) :
    atInfinity U (effect A) ω = (1/2 : ℝ) • (ω + atInfinity U A ω) := by
  funext w
  have ht := ((tendsto_const_nhds (x := ω w)).add
    (h.infinity U A w)).const_smul (1/2 : ℝ)
  apply tendsto_nhds_unique (h.infinity U _ w)
  refine ht.congr fun x => ?_
  have hu : ∑ i : Ind, (1 : Mat) i.1 i.2 * ω (w ++ [(x,i)]) = ω w := by
    simp [Matrix.one_apply,Fintype.sum_prod_type,ite_mul,h.trace]
  simp only [tailAt,effect,Matrix.smul_apply,Matrix.add_apply,smul_eq_mul,mul_assoc,
    add_mul,← Finset.mul_sum,Finset.sum_add_distrib,hu,Complex.real_smul,Complex.ofReal_div,
    Complex.ofReal_one,Complex.ofReal_ofNat]

theorem infinity_neg (h : Valid ω) (U : Ultrafilter V) (A : Mat) :
    atInfinity U (-A) ω = -atInfinity U A ω := by
  funext w
  apply tendsto_nhds_unique (h.infinity U _ w)
  exact (h.infinity U A w).neg.congr fun x => by simp [tailAt]

theorem infinity_add (h : Valid ω) (k : Valid η) (U : Ultrafilter V) (A : Mat) :
    atInfinity U A (ω+η) = atInfinity U A ω + atInfinity U A η := by
  funext w
  apply tendsto_nhds_unique ((h.add k).infinity U _ w)
  exact ((h.infinity U A w).add (k.infinity U A w)).congr fun x => by
    simp [tailAt,mul_add,Finset.sum_add_distrib]

theorem infinity_scale (h : Valid ω) {r : ℝ} (hr : 0 ≤ r) (U : Ultrafilter V) (A : Mat) :
    atInfinity U A (r • ω) = r • atInfinity U A ω := by
  funext w
  apply tendsto_nhds_unique ((h.scale hr).infinity U _ w)
  exact ((h.infinity U A w).const_smul r).congr fun x => by
    simp [tailAt,Finset.mul_sum,mul_left_comm]

structure Selector (T : Table V → Table V) : Prop where
  pos : ∀ {ω}, Valid ω → Valid (T ω)
  rem : ∀ {ω}, Valid ω → Valid (ω - T ω)
  add : ∀ {ω η}, Valid ω → Valid η → T (ω+η) = T ω + T η

variable {T S : Table V → Table V}

theorem selector_id : Selector (id : Table V → Table V) :=
  ⟨fun h => h,fun {ω} h => by simpa using h.scale (le_refl (0:ℝ)),fun _ _ => rfl⟩

theorem Selector.comp (h : Selector T) (k : Selector S) : Selector (T ∘ S) := by
  refine ⟨fun g => h.pos (k.pos g),?_,?_⟩
  · intro ω g
    rw [Function.comp_apply,show ω - T (S ω) = (ω-S ω)+(S ω-T (S ω)) by abel]
    exact (k.rem g).add (h.rem (k.pos g))
  intro ω η g f
  simp only [Function.comp_apply,k.add g f,h.add (k.pos g) (k.pos f)]

theorem selector_effect (hu : Escapes U) (ha : Mirror A) :
    Selector (atInfinity U (effect A)) := by
  refine ⟨fun h => h.project hu ha,?_,fun h k => infinity_add h k _ _⟩
  intro ω h
  have he : ω - atInfinity U (effect A) ω = atInfinity U (effect (-A)) ω := by
    rw [infinity_effect h,infinity_effect h,infinity_neg h]
    module
  rw [he]
  exact h.project hu ha.neg

def selected (ω : Table V) : Set (Table V) :=
  {η | Local η ∧ ∃ (T : Table V → Table V) (t : ℝ), Selector T ∧ 0 < t ∧ T ω = t • η}

theorem selected_self (h : Local ω) : ω ∈ selected ω :=
  ⟨h,id,1,selector_id,zero_lt_one,by simp⟩

theorem selected_effect (hw : ω ∈ selected η) (hu : Escapes U) (ha : Mirror A) :
    ∃ t : ℝ, 0 ≤ t ∧ ∃ ξ ∈ selected η, atInfinity U (effect A) ω = t • ξ := by
  obtain ⟨h,T,t,hT,ht,he⟩ := hw
  let m := atInfinity U (effect A) ω
  have hm : Valid m := h.valid.project hu ha
  rcases hm.weight.2.eq_or_lt with e|e
  · exact ⟨0,le_rfl,ω,⟨h,T,t,hT,ht,he⟩,by rw [zero_smul]; exact hm.zero e.symm⟩
  refine ⟨_,e.le,_,⟨hm.normalize e,atInfinity U (effect A) ∘ T,t * (m []).re,
    (selector_effect hu ha).comp hT,mul_pos ht e,?_⟩,(smul_inv_smul₀ e.ne' m).symm⟩
  rw [Function.comp_apply,he,infinity_scale h.valid ht.le,mul_smul,smul_inv_smul₀ e.ne']

section Selection

variable {ι : Type} {b : Table V → ℝ} {f : ι → Table V → ℝ}

def AdditiveOnStates (b : Table V → ℝ) :=
  ∀ {x y}, Valid x → Valid y → b (x+y) = b x + b y

theorem Selector.split (h : Selector T) (k : AdditiveOnStates b) (g : Valid ω) :
    b ω = b (T ω) + b (ω - T ω) := by
  simpa using k (h.pos g) (h.rem g)

/-- Every subset inequality may be tested with a different positive map at
each index. No independence or commutation of those maps is needed. -/
theorem select_finset (s : Finset ι) (hb : AdditiveOnStates b)
    (hf : ∀ i, AdditiveOnStates (f i)) {T : ι → Table V → Table V} (ht : ∀ i, Selector (T i))
    (h : ∀ x, Valid x → ∀ r ⊆ s, 0 ≤ b x + ∑ i ∈ r, f i x) (hw : Valid ω) :
    0 ≤ b ω + ∑ i ∈ s, f i (T i ω) := by
  induction s using Finset.induction_on generalizing b with
  | empty => simpa using h ω hw ∅ (Finset.Subset.refl _)
  | @insert i s hi ih =>
    let a := fun x => b x + f i (T i x)
    have ha : AdditiveOnStates a := by
      intro x y hx hy
      simp only [a,hb hx hy,(ht i).add hx hy,hf i ((ht i).pos hx) ((ht i).pos hy)]
      abel
    have he (x) (hx : Valid x) (r : Finset ι) (hr : r ⊆ s) : 0 ≤ a x + ∑ j ∈ r, f j x := by
      have hp := h _ ((ht i).pos hx) (insert i r) (Finset.insert_subset_insert i hr)
      have hn := h _ ((ht i).rem hx) r (hr.trans (Finset.subset_insert _ _))
      rw [Finset.sum_insert (show i ∉ r from fun h => hi (hr h))] at hp
      have hs : ∑ j ∈ r, f j x = (∑ j ∈ r, f j (T i x)) + ∑ j ∈ r, f j (x - T i x) := by
        rw [← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun j _ => (ht i).split (hf j) hx
      unfold a
      rw [(ht i).split hb hx,hs]
      linarith
    rw [Finset.sum_insert hi,← add_assoc]
    exact ih ha he

end Selection
end Nematic
