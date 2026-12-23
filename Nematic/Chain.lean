module

public import Nematic.Channel

/-!
# Finite stationary strips with a prescribed two-column marginal
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace Nematic


namespace Strip
variable {D X : Type} [Fintype D] [Fintype X] {n : ℕ} {S : Source D}

structure Track (S : Source D) (n : ℕ) (A : Pairing D X) (p : ℕ → C → X) : Prop where
  pos : Positive A
  legal : ∀ i ≤ n, ∀ j ≤ n, ∀ a b, p i a = p j b → i = j ∧ a = b
  single : ∀ i ≤ n, ∀ v, finish A (relabel (p i) v) = S.single v
  adjacent : ∀ i < n, ∀ w v, finish A (relabel (p i) w ++ relabel (p (i+1)) v) = S.double w v
  edge : ∀ v, read A (relabel (p n) v) = propagate S.K v S.start

namespace Track
variable {A : Pairing D X} {p : ℕ → C → X}

def next (p : ℕ → C → X) (n i : ℕ) : C → X ⊕ C :=
  if i ≤ n then Sum.inl ∘ p i else Sum.inr

theorem nil (h : Track S n A p) : read A [] = S.start :=
  (h.edge []).trans S.stationary

theorem normalized (h : Track S n A p) : finish A ∈ ensembles X :=
  h.pos.rep.normal (by rw [finish,h.nil,S.start_norm])

theorem begin (S : Source D) :
    Track S 0 (attach S.startKernel S.K) (fun _ => Sum.inr) := by
  refine ⟨S.start_pos.attach S.kraus,?_,?_,by simp, S.last _ S.start_read⟩
  · intro i hi j hj a b he
    exact ⟨by omega,Sum.inr.inj he⟩
  · intro i _ v
    rw [finish,S.last _ S.start_read]
    rfl

theorem more (h : Track S n A p) : Track S (n+1) (attach A S.K) (next p n) := by
  have he (i : ℕ) (hi : i ≤ n) (v : Word C) :
      relabel (next p n i) v = relabel Sum.inl (relabel (p i) v) := by
    rw [next,ite_eq_left hi,relabel_comp]
  have hf : next p n (n+1) = Sum.inr := by simp [next]
  refine ⟨h.pos.attach S.kraus,?_,?_,?_,by rw [hf]; exact S.last _ h.nil⟩
  · intro i hi j hj a b hv
    unfold next at hv
    split_ifs at hv
    · exact h.legal i ‹_› j ‹_› a b (Sum.inl.inj hv)
    · contradiction
    · contradiction
    · exact ⟨by omega,Sum.inr.inj hv⟩
  · intro i hi v
    rcases Nat.eq_or_lt_of_le hi with rfl|hl
    · rw [hf,finish,S.last _ h.nil]; rfl
    · rw [he i (by omega),S.left,h.single i (by omega)]
  · intro i hi u v
    rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hi) with rfl|hl
    · rw [he _ le_rfl,hf]
      exact S.follow A _ _ _ (h.edge u)
    · rw [he i (by omega),he (i+1) (by omega),← relabel_append,S.left,h.adjacent i hl]

end Track

theorem Source.strip (S : Source D) (n : ℕ) :
    ∃ (X : Type) (_ : Fintype X) (A : Pairing D X) (p : ℕ → C → X), Track S n A p := by
  induction n with
  | zero => exact ⟨_,inferInstance,_,_,Track.begin S⟩
  | succ n ih =>
    obtain ⟨X,_,A,p,h⟩ := ih
    exact ⟨X ⊕ C,inferInstance,_,_,h.more⟩

end Strip
end Nematic
