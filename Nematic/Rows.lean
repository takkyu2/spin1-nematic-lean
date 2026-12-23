module

public import Nematic.Copies

/-!
# Independent rows of three-spin columns
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace Nematic


namespace Strip

variable {X D : Type} [Fintype D] [Fintype X]

def cells (p : ℕ → ℕ → C → X) (r i : ℕ) (u v : Word C) : Word X :=
  relabel (p r i) u ++ relabel (p r (i+1)) v

structure Stack (S : Source D) (n : ℕ) (m : Table X) (p : ℕ → ℕ → C → X) : Prop where
  valid : m ∈ ensembles X
  legal : ∀ r ≤ n, ∀ s ≤ n, ∀ i ≤ n, ∀ j ≤ n, ∀ a b,
    p r i a = p s j b → r=s ∧ i=j ∧ a=b
  single : ∀ r ≤ n, ∀ i ≤ n, ∀ u, m (relabel (p r i) u) = S.single u
  double : ∀ r ≤ n, ∀ i < n, ∀ u v, m (cells p r i u v) = S.double u v
  single2 : ∀ r ≤ n, ∀ s ≤ n, r ≠ s → ∀ i ≤ n, ∀ u v,
    m (relabel (p r i) u ++ relabel (p s i) v) = S.single u * S.single v
  double2 : ∀ r ≤ n, ∀ s ≤ n, r ≠ s → ∀ i < n, ∀ u v w z,
    m (cells p r i u v ++ cells p s i w z) = S.double u v * S.double w z

theorem Source.stack (S : Source D) (n : ℕ) :
    ∃ (Y : Type) (_ : Fintype Y) (m : Table Y) (p : ℕ → ℕ → C → Y), Stack S n m p := by
  obtain ⟨X,_,A,g,hg⟩ := S.strip n
  obtain ⟨Y,_,m,f,hm,hf⟩ := copies (Finset.range (n+1)) hg.normalized
  have hm' {i : ℕ} (h : i ≤ n) : i ∈ Finset.range (n+1) := Finset.mem_range.mpr (by omega)
  refine ⟨Y,inferInstance,m,fun r i => f r ∘ g i,hm,?_,?_,?_,?_,?_⟩
  · intro r hr s hs i hi j hj a b he
    obtain ⟨hx,hy⟩ := hf.1 r (hm' hr) s (hm' hs) (g i a) (g j b) he
    exact ⟨hx,hg.legal i hi j hj a b hy⟩
  · intro r hr i hi u
    rw [← relabel_comp,hf.2.1 r (hm' hr),hg.single _ hi]
  · intro r hr i hi u v
    unfold cells
    rw [← relabel_comp,← relabel_comp,← relabel_append,hf.2.1 r (hm' hr),hg.adjacent _ hi]
  · intro r hr s hs hn i hi u v
    rw [← relabel_comp,← relabel_comp,hf.2.2 r (hm' hr) s (hm' hs) hn,
      hg.single _ hi,hg.single _ hi]
  · intro r hr s hs hn i hi u v w z
    unfold cells
    simp only [← relabel_comp,← relabel_append,hf.2.2 r (hm' hr) s (hm' hs) hn,
      hg.adjacent _ hi]

namespace Stack
variable {S : Source D} {m : Table X} {n : ℕ} {p : ℕ → ℕ → C → X} (h : Stack S n m p)
include h

theorem rep : Rep m := ensemble_family h.valid

theorem neq {r s i j : ℕ} {a b : C} (hr : r ≤ n) (hs : s ≤ n)
    (hi : i ≤ n) (hj : j ≤ n) (hne : r ≠ s ∨ i ≠ j ∨ a ≠ b) :
    p r i a ≠ p s j b := by
  intro he
  have := h.legal _ hr _ hs _ hi _ hj _ _ he
  tauto

theorem cross {r s i : ℕ} (hr : r ≤ n) (hs : s ≤ n) (hn : r ≠ s) (hi : i < n)
    (a b : C) (x y z t : Ind) :
    m [(p r i a,x),(p s i b,y),(p r (i+1) a,z),(p s (i+1) b,t)] =
      S.double [(a,x)] [(a,z)] * S.double [(b,y)] [(b,t)] := by
  rw [← h.double2 _ hr _ hs hn _ hi]
  have he := h.neq hs hr hi.le (Nat.succ_le_of_lt hi) (a:=b) (b:=a) (.inl hn.symm)
  rw [← h.rep.word,← h.rep.word]
  simp only [cells,relabel_cons,relabel_nil,List.cons_append,List.nil_append,wordOp_cons,
    wordOp_nil,mul_one]
  rw [← Matrix.mul_assoc (unitOp (p s i b) _),← Matrix.mul_assoc (unitOp (p r (i+1) a) _),
    unitOp_commute he y z]

end Stack
end Strip
end Nematic
