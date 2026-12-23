module

public import Nematic.TileLift
public import Nematic.Letters

/-!
# Finite sums of lifted spin words
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace Nematic


namespace Tile
open Matrix Stencil Angular Ledger

variable {n : ℕ} {X Y : Type} [Fintype X] [Fintype Y]

theorem extend_unit (p : X ↪ Y) (i : X) (a : Ind) :
    extendOp p (unitOp i a) = unitOp (p i) a := by
  simpa [relabel] using extend_word p [(i,a)]

theorem extend_atom (p : X ↪ Y) (e : Link X) :
    extendOp p (atom e) = atom (onSite p e) := by
  rcases e with ⟨b,x,y⟩
  cases b <;> simp [atom,onSite,anti,swapOp,extend_sum,extend_mul,extend_unit]

theorem extend_chain (p : X ↪ Y) (w : Chain X) :
    extendOp p (word w) = word (rename p w) := by
  induction w with
  | nil => simp [word,rename]
  | cons e w ih =>
    rw [show word (e::w) = atom e * word w by simp [word],extend_mul,ih,extend_atom]
    simp [word,rename]

omit [Fintype X] [Fintype Y] in
theorem valid_map (p : X ↪ Y) {w : Chain X} (h : Valid w) : Valid (rename p w) := by
  intro e he
  obtain ⟨z,hz,rfl⟩ := List.mem_map.mp he
  exact p.injective.ne (h _ hz)

def placed (p : Four ↪ Fin n) (t : Term) := rename p t.w

theorem term_eq (p : Four ↪ Fin n) (t : Term) :
    extendOp p (term t) = (t.coeff:ℂ) •
      (word (placed p t) + (word (placed p t))ᴴ) := by
  rw [term,extend_smul,extend_add,extend_adj,extend_chain]
  rfl

def codeRow (ts : List Term) : Row := ts.map fun t => (t.tag,t.coeff)

abbrev Deck (n : ℕ) := List (Piece n)
def operator (l : Deck n) : Op (Fin n) := (l.map Piece.op).sum
def codes (l : Deck n) : Row := l.flatMap fun P => codeRow P.block.ops
def valid (l : Deck n) : Prop := ∀ P ∈ l, P.block.valid = true
def outputRow (l : Deck n) (s : ℕ) : Row := l.flatMap fun P => P.targets s

theorem append_op (l r : Deck n) : operator (l++r) = operator l + operator r := by
  simp [operator]

theorem operator_action (l : Deck n) (h : valid l) (ψ : Wave (Fin n)) (σ : Config (Fin n)) :
    (operator l *ᵥ ψ) σ =
      linear (fun i => ψ (Digits.unrank n i)) (outputRow l (Digits.rank σ)) := by
  induction l with
  | nil => simp [operator,outputRow]
  | cons P l ih =>
    rw [show operator (P::l) = P.op + operator l by simp [operator],
      add_mulVec,Pi.add_apply,P.action (h _ List.mem_cons_self),
      ih (fun p hp => h _ (List.mem_cons_of_mem _ hp))]
    exact (linear_append _ _ _).symm

theorem piece_scalar (p : Four ↪ Fin n) (ts : List Term) (h : proper ts = true) :
    Commute (raiseOp (Fin n)) (extendOp p (matrix ts)) ∧
    (extendOp p (matrix ts)).IsHermitian := by
  induction ts with
  | nil =>
    have he : extendOp p 0 = 0 := by ext; simp [extendOp]
    simp [matrix,he]
  | cons t ts ih =>
    have ht := valid_map p (good h t List.mem_cons_self)
    rw [show matrix (t::ts) = term t + matrix ts by simp [matrix],extend_add,term_eq]
    simp only [proper,List.all_cons,Bool.and_eq_true] at h
    have hh := ih h.2
    refine ⟨Commute.add_right ?_ hh.1,IsHermitian.add ?_ hh.2⟩
    · apply Commute.smul_right
      rw [placed,word_star _ ht]
      exact (word_up _ ht).add_right (word_up _ (reverse_valid ht))
    · simp [Matrix.IsHermitian,conjTranspose_smul,conjTranspose_add,add_comm]

theorem scalar (l : Deck n) (h : valid l) :
    Commute (raiseOp (Fin n)) (operator l) ∧ (operator l).IsHermitian := by
  induction l with
  | nil => simp [operator]
  | cons P l ih =>
    have ht := h P List.mem_cons_self
    rw [Block.valid,Bool.and_eq_true] at ht
    have hh := piece_scalar P.sites P.block.ops ht.1
    have hl := ih (fun p hp => h _ (List.mem_cons_of_mem _ hp))
    rw [show operator (P::l) = P.op + operator l by simp [operator]]
    exact ⟨hh.1.add_right hl.1,hh.2.add hl.2⟩

end Tile
end Nematic
