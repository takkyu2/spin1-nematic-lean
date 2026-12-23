module

public import Nematic.Cost

/-!
# Simultaneous probability mixing on pairwise disjoint edges
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace Nematic


variable {X ι : Type} [Fintype X] {J K : ℝ} {m : Table X} {p : Config X → ℝ}

structure Adjustment (X : Type) where
  f : Bool ↪ X
  u : Move
  ε : ℝ
  range : ε ∈ Set.Icc (0 : ℝ) 1

def Adjustment.mix (a : Adjustment X) (p : Config X → ℝ) := blend a.ε p a.f a.u

def Adjustment.charge (a : Adjustment X) (J K : ℝ) (e : X × X) := tax J K a.ε a.f e

def Adjustment.improvement (a : Adjustment X) (J K : ℝ) (m : Table X) :=
  rate J K a.u * (jump (rootState (a.mix (law m))) a.f a.u - jump m a.f a.u) -
    8 * (∑ v, rate J K v) * a.ε

theorem Adjustment.prob (a : Adjustment X) (h : ProbLaw p) : ProbLaw (a.mix p) :=
  h.blend a.range _ _

omit [Fintype X] in
theorem Adjustment.swap {a b : Adjustment X} (h : Apart a.f b.f) (p : Config X → ℝ) :
    a.mix (b.mix p) = b.mix (a.mix p) := by
  funext σ
  simp only [Adjustment.mix,blend,h.swap a.u b.u]
  ring

theorem ProbLaw.root (h : ProbLaw p) : rootState p ∈ ensembles X :=
  root_ensemble h.nonneg h.mass

theorem Adjustment.change_le (a : Adjustment X) (h : Interior J K) (hp : ProbLaw p)
    (g : Bool ↪ X) :
    gain J K (rootState p) (g false) (g true) ≤
    gain J K (rootState (a.mix p)) (g false) (g true) + a.charge J K (g false,g true) := by
  simpa only [mix,charge,adjusted,root_law hp.nonneg] using move_cost h hp.root a.range a.f g a.u

theorem Adjustment.away (a : Adjustment X) (h : Interior J K) (hp : ProbLaw p)
    {g : Bool ↪ X} (hg : Apart a.f g) :
    gain J K (rootState p) (g false) (g true) ≤
    gain J K (rootState (a.mix p)) (g false) (g true) := by
  have ht : ¬ Touch a.f (g false,g true) := by
    simp only [Touch,not_or]
    exact ⟨(hg false false).symm,(hg false true).symm,(hg true false).symm,(hg true true).symm⟩
  simpa only [charge,tax,ite_eq_right ht,add_zero] using a.change_le h hp g

def batchTax (J K : ℝ) (s : Finset ι) (a : ι → Adjustment X) (e : X × X) :=
  ∑ i ∈ s, (a i).charge J K e

theorem mix_batch (h : Interior J K) (hp : ProbLaw p)
    (s : Finset ι) (a : ι → Adjustment X)
    (hs : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → Apart (a i).f (a j).f) :
    ∃ q, ProbLaw q ∧
    (∀ g : Bool ↪ X, gain J K (rootState p) (g false) (g true) ≤
      gain J K (rootState q) (g false) (g true) + batchTax J K s a (g false,g true)) ∧
    (∀ i ∈ s, let f := (a i).f
      gain J K (rootState ((a i).mix p)) (f false) (f true) ≤
        gain J K (rootState q) (f false) (f true)) ∧
    (∀ b : Adjustment X, (∀ i ∈ s, Apart (a i).f b.f) →
      gain J K (rootState (b.mix p)) (b.f false) (b.f true) ≤
      gain J K (rootState (b.mix q)) (b.f false) (b.f true)) := by
  induction s using Finset.induction_on with
  | empty => exact ⟨p,hp,by simp [batchTax],by simp,by simp⟩
  | @insert i s hi ih =>
    have hd (j) (hj : j ∈ s) : Apart (a i).f (a j).f :=
      hs _ (Finset.mem_insert_self i s) _ (Finset.mem_insert_of_mem hj)
        (by intro e; exact hi (e.symm ▸ hj))
    obtain ⟨q,hq,hg,hf,hb⟩ := ih (fun x hx y hy =>
      hs x (Finset.mem_insert_of_mem hx) y (Finset.mem_insert_of_mem hy))
    refine ⟨(a i).mix q,(a i).prob hq,?_,?_,?_⟩
    · intro g
      rw [batchTax,Finset.sum_insert hi,← add_assoc]
      exact (hg g).trans (add_le_add ((a i).change_le h hq g) le_rfl)
    · intro j hj
      rcases Finset.mem_insert.mp hj with rfl|hj
      · exact hb _ fun k hk => (hd k hk).symm
      exact (hf _ hj).trans ((a _).away h hq (hd _ hj))
    · intro b hu
      have hdi := hu i (Finset.mem_insert_self _ _)
      rw [← Adjustment.swap hdi]
      exact (hb _ (fun j hj => hu _ (Finset.mem_insert_of_mem hj))).trans
        ((a i).away h (b.prob hq) hdi)

end Nematic
