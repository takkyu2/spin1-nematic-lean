module

public import Nematic.Chain

/-!
# Independent copies of a finite state and their mixed moments
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace Nematic


namespace Strip

variable {X Y G : Type} [Fintype X] [Fintype Y]

theorem combine {m : Table X} {n : Table Y} (hm : m ∈ ensembles X) (hn : n ∈ ensembles Y) :
    ∃ p ∈ ensembles (X ⊕ Y), ∀ u v, p (pairWord u v) = m u * n v := by
  obtain ⟨ψ,rfl⟩ := ensemble_family hm
  obtain ⟨φ,rfl⟩ := ensemble_family hn
  let ξ := fun z : Config X × Config Y => fun s : Config (X ⊕ Y) =>
    ψ z.1 (s ∘ Sum.inl) * φ z.2 (s ∘ Sum.inr)
  have he (u : Word X) (v : Word Y) :
      family ξ (pairWord u v) = family ψ u * family φ v := by
    rw [family_apply,family_apply,family_apply,Fintype.sum_prod_type,Finset.sum_mul_sum]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    simp only [ev,Matrix.mulVec,dotProduct,sum_sides,word_factor,ξ,map_mul]
    rw [Finset.sum_mul_sum]
    refine Finset.sum_congr rfl fun s _ => Finset.sum_congr rfl fun t _ => ?_
    rw [Finset.mul_sum,Finset.mul_sum,Finset.mul_sum (a:=conj (φ j t)),Finset.sum_mul_sum]
    simp only [Finset.mul_sum]
    exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by
      change conj (ψ i s) * conj (φ j t) * (wordOp u s a * wordOp v t b * (ψ i a * φ j b)) = _
      ring
  exact ⟨_,family_normal _ (by
    change family ξ (pairWord [] []) = _
    rw [he,ensemble_empty hm,ensemble_empty hn,one_mul]),he⟩

variable {m : Table X} {p : G → X → Y} {r : Table Y}

def Independent (F : Finset G) (m : Table X) (r : Table Y) (p : G → X → Y) : Prop :=
  (∀ i ∈ F, ∀ j ∈ F, ∀ x y, p i x = p j y → i = j ∧ x = y) ∧
    (∀ i ∈ F, ∀ w, r (relabel (p i) w) = m w) ∧
    ∀ i ∈ F, ∀ j ∈ F, i ≠ j → ∀ u v,
      r (relabel (p i) u ++ relabel (p j) v) = m u * m v

theorem independent_insert {F : Finset G} {i : G} (hi : i ∉ F) (hm : m ∈ ensembles X)
    (hr : r ∈ ensembles Y) (h : Independent F m r p) {q : Table (Y ⊕ X)}
    (hq : q ∈ ensembles (Y ⊕ X)) (he : ∀ u v, q (pairWord u v) = r u * m v) :
    Independent (insert i F) m q (fun j => if j = i then Sum.inr else Sum.inl ∘ p j) := by
  have hl (u) : q (relabel Sum.inl u) = r u := by
    simpa [pairWord,ensemble_empty hm] using he u []
  have hb (v) : q (relabel Sum.inr v) = m v := by
    simpa [pairWord,ensemble_empty hr] using he [] v
  have hrev (u v) : q (relabel Sum.inr v ++ relabel Sum.inl u) = r u * m v := by
    rw [(show Rep q from ensemble_family hq).swap]
    · exact he _ _
    · rw [sites_relabel,sites_relabel]
      simp [Finset.disjoint_left]
  have ho {j} (hj : j ∈ F) : j ≠ i := by rintro rfl; contradiction
  unfold Independent
  dsimp only
  refine ⟨?_,?_,?_⟩
  · intro j hj' k hk' x y hv
    rcases Finset.mem_insert.mp hj' with rfl|hj <;> rcases Finset.mem_insert.mp hk' with rfl|hk
    · simp at hv; exact ⟨rfl,hv⟩
    · simp [ho hk] at hv
    · simp [ho hj] at hv
    · simp only [ho hj,ho hk,ite_false,Function.comp_apply,Sum.inl.injEq] at hv
      exact h.1 j hj k hk _ _ hv
  · intro j hj' w
    rcases Finset.mem_insert.mp hj' with rfl|hj
    · simpa using hb w
    · rw [ite_eq_right (ho hj),← relabel_comp,hl,h.2.1 _ hj]
  · intro j hj' k hk' hjk u v
    rcases Finset.mem_insert.mp hj' with rfl|hj <;> rcases Finset.mem_insert.mp hk' with rfl|hk
    · contradiction
    · rw [ite_eq_left rfl,ite_eq_right (ho hk),← relabel_comp,hrev,h.2.1 _ hk,mul_comm]
    · rw [ite_eq_right (ho hj),ite_eq_left rfl,← relabel_comp]
      exact (he _ _).trans (by rw [h.2.1 _ hj])
    · rw [ite_eq_right (ho hj),ite_eq_right (ho hk),← relabel_comp,← relabel_comp,← relabel_append,
        hl,h.2.2 j hj k hk hjk]

theorem copies (F : Finset G) (hm : m ∈ ensembles X) :
    ∃ (Y : Type) (_ : Fintype Y) (r : Table Y) (p : G → X → Y),
      r ∈ ensembles Y ∧ Independent F m r p := by
  induction F using Finset.induction_on with
  | empty => exact ⟨X,inferInstance,m,fun _ => id,hm,by simp [Independent]⟩
  | @insert i F hi ih =>
    obtain ⟨Y,_,r,p,hr,h⟩ := ih
    obtain ⟨q,hq,he⟩ := combine hr hm
    exact ⟨Y ⊕ X,inferInstance,_,_,hq,independent_insert hi hm hr h hq he⟩

end Strip
end Nematic
