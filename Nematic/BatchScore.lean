module

public import Nematic.Batch
public import Nematic.Form

/-!
# Bounding the joint improvement by the energy deficit
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace Nematic


variable {X ι : Type} [Fintype X] {E : Bonds X} {J K : ℝ} {m g : Table X}

def targetEdge (E : Bonds X) (a : Adjustment X) :=
  if (a.f false,a.f true) ∈ E then (a.f false,a.f true) else (a.f true,a.f false)

omit [Fintype X] in
theorem target_mem {a : Adjustment X} (h : Joins E a.f) : targetEdge E a ∈ E := by
  unfold targetEdge
  split
  · assumption
  · next hh => exact h.resolve_left hh

omit [Fintype X] in
theorem target_ne {a b : Adjustment X} (h : Apart a.f b.f) (E : Bonds X) :
    targetEdge E a ≠ targetEdge E b := by
  unfold targetEdge
  intro he
  have hc := congrArg Prod.fst he
  split_ifs at hc <;> exact h _ _ hc

theorem target_gain (hm : Rep m) (a : Adjustment X) (E : Bonds X) (J K : ℝ) :
    gain J K m (targetEdge E a).1 (targetEdge E a).2 = gain J K m (a.f false) (a.f true) := by
  unfold targetEdge
  split
  · rfl
  exact hm.gain_symm J K (a.f.injective.ne (by decide))

omit [Fintype X] in
theorem target_charge (a : Adjustment X) (E : Bonds X) (J K : ℝ) :
    a.charge J K (targetEdge E a) = a.ε * ∑ v, rate J K v := by
  simp only [Adjustment.charge,tax,Touch,targetEdge]
  split <;> simp

theorem batch_score (h : Interior J K) (hm : m ∈ ensembles X)
    (he : Simple E) (hd : ∀ x, (incident E x).card ≤ 4) (hg : Ground J K E g)
    (s : Finset ι) (a : ι → Adjustment X)
    (hs : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → Apart (a i).f (a j).f)
    (hj : ∀ i ∈ s, Joins E (a i).f) :
    ∑ i ∈ s, (a i).improvement J K m ≤ score J K E g - score J K E m := by
  obtain ⟨q,hq,hb,hf,_⟩ := mix_batch h (prob_law hm) s a hs
  have hr : Rep m := ensemble_family hm
  let T := batchTax J K s a
  let cost := fun e : X × X =>
    gain J K (rootState q) e.1 e.2 - gain J K m e.1 e.2 + T e
  have hc (e) (hee : e ∈ E) : 0 ≤ cost e := by
    have hd := gain_dominate h hr (he e hee).1
    have h1 := hb (pairEmb (he e hee).1)
    change gain _ _ _ e.1 e.2 ≤ gain _ _ _ e.1 e.2 + T e at h1
    unfold cost
    linarith
  let p := fun i => targetEdge E (a i)
  have hp : Set.InjOn p s := by
    intro i hi j hj heq
    exact of_not_not fun hn => target_ne (hs i hi j hj hn) E heq
  have hq' : s.image p ⊆ E := Finset.image_subset_iff.mpr fun i hi => target_mem (hj i hi)
  have ht : ∑ i ∈ s, cost (p i) ≤ ∑ e ∈ E, cost e := by
    rw [← Finset.sum_image hp]
    exact Finset.sum_le_sum_of_subset_of_nonneg hq' fun e he _ => hc e he
  let charge := fun i => 8 * (∑ v, rate J K v) * (a i).ε
  have hu : ∑ e ∈ E, T e ≤ ∑ i ∈ s, charge i := by
    unfold T batchTax
    rw [Finset.sum_comm]
    refine Finset.sum_le_sum fun i hi => ?_
    simpa only [charge,Adjustment.charge,Nat.cast_ofNat,show (2:ℝ)*4 = 8 by norm_num] using
      tax_sum h (a i).range.1 (a i).f 4 (E := E) (fun _ => hd _)
  have hx (i) (hi : i ∈ s) : (a i).improvement J K m ≤ cost (p i) - charge i := by
    unfold Adjustment.improvement cost p
    change _ - charge i ≤ _ - charge i
    refine sub_le_sub ?_ le_rfl
    rw [target_gain (rep_root _),target_gain hr]
    have hb := move_cost_main h hm (a i).range (a i).f (a i).u
    apply hb.trans
    refine add_le_add (sub_le_sub (hf i hi) le_rfl) ?_
    rw [← target_charge (a i) E]
    exact Finset.single_le_sum (f := fun j => (a j).charge J K (targetEdge E (a i)))
      (fun j _ => tax_nonneg h (a j).range.1 _ _) hi
  apply (Finset.sum_le_sum hx).trans
  rw [Finset.sum_sub_distrib]
  have heq : ∑ e ∈ E, cost e =
      score J K E (rootState q) - score J K E m + ∑ e ∈ E, T e := by
    simp only [cost,score,Finset.sum_add_distrib,Finset.sum_sub_distrib]
  linarith only [heq,ht,hu,hg.2 _ hq.root]

end Nematic
