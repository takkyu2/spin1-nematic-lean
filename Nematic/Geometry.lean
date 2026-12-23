module

public import Nematic.Deck
public import Nematic.Form

/-!
# The geometric check for the signed spin words on a patch
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace Nematic


namespace Tile
open Matrix Stencil Angular Ledger

variable {n : ℕ} {q : Fin n ↪ Cell} {B : Bank} {ω : State}

def aligned (q : Fin n ↪ Cell) (B : Bank) (l : Deck n) : Bool :=
  l.all fun P => P.block.ops.all fun t => decide
    (rename q (placed P.sites t) = rename (rigid t.turn t.flipX t.flipY t.offset) (B t.tag))

def Matches (q : Fin n ↪ Cell) (B : Bank) (ω : State) (l : Deck n) : Prop :=
  ∀ P ∈ l, ∀ t ∈ P.block.ops, (read ω (rename q (placed P.sites t))).re = observe ω B t.tag

theorem matches_of_alignment (ht : TI ω) (hs : PointGroup.Symmetric ω) {l : Deck n}
    (h : aligned q B l = true) : Matches q B ω l := by
  simp only [aligned,List.all_eq_true,decide_eq_true_eq] at h
  intro P hP t hT
  rw [h _ hP _ hT,rigid_read ht hs]
  rfl

variable {U : Op (Fin n)}

theorem reset_word (ht : TI ω) (g : Change U) (q : Fin n ↪ Cell) (w : Chain (Fin n)) :
    moment (pull q ω) (act Uᴴ (word w)) = read ω (rename q w) := by
  rw [← transform g,← act_comp,g.gate.rev,act,conjTranspose_one,one_mul,mul_one,local_read ht]

theorem mean_term (ht : TI ω) (g : Change U) (q : Fin n ↪ Cell)
    (p : Four ↪ Fin n) (t : Term) :
    (moment (pull q ω) (act Uᴴ (extendOp p (term t)))).re =
      2 * t.coeff * (read ω (rename q (placed p t))).re := by
  rw [term_eq,act_smul,act_add,act_adj,moment_smul,moment_add,(ht.1.rep q).adj,
    reset_word ht g]
  simp [Complex.mul_re]
  ring

theorem piece_value (ht : TI ω) (g : Change U) (q : Fin n ↪ Cell) (B : Bank)
    (p : Four ↪ Fin n) (ts : List Term)
    (h : ∀ t ∈ ts, (read ω (rename q (placed p t))).re = observe ω B t.tag) :
    (moment (pull q ω) (act Uᴴ (extendOp p (matrix ts)))).re =
    2 * Ledger.value (observe ω B) (codeRow ts) := by
  induction ts with
  | nil =>
    have he : extendOp p 0 = 0 := by ext; simp [extendOp]
    simp [matrix,he,codeRow,Ledger.value,act,moment]
  | cons t ts ih =>
    rw [show matrix (t::ts) = term t + matrix ts by simp [matrix],extend_add,act_add,moment_add,
      Complex.add_re,ih (fun a ha => h _ (List.mem_cons_of_mem _ ha)),mean_term ht g,
      h _ List.mem_cons_self,show codeRow (t::ts) = (t.tag,t.coeff)::codeRow ts from rfl,
      value_cons]
    ring

theorem value_append (f : ℕ → ℝ) (r t : Row) : value f (r ++ t) = value f r + value f t := by
  simp [value]

theorem mean (ht : TI ω) (g : Change U) {l : Deck n} (h : Matches q B ω l) :
    (moment (pull q ω) (act Uᴴ (operator l))).re = 2 * value (observe ω B) (codes l) := by
  induction l with
  | nil => simp [operator,codes,act,moment,value]
  | cons P l ih =>
    rw [show operator (P::l) = P.op + operator l by simp [operator],
      act_add,moment_add,Complex.add_re,Piece.op,piece_value ht g q B _ _ (h _ List.mem_cons_self),
      ih (fun a ha => h _ (List.mem_cons_of_mem _ ha)),
      show codes (P::l) = codeRow P.block.ops ++ codes l from rfl,
      value_append,mul_add]

open scoped ComplexOrder in
theorem bound (ht : TI ω) {l : Deck n} (h : Matches q B ω l) (s : ℤ)
    (hp : (operator l + (s:ℂ) • (1 : Op (Fin n))).PosSemidef) :
    0 ≤ 2 * value (observe ω B) (codes l) + s := by
  obtain ⟨U,g⟩ := Angular.change (Fin n)
  have he := form_nn (ht.1.rep q) hp Uᴴ
  change 0 ≤ (moment _ (act _ _)).re at he
  rw [act_add,act_smul,g.gate.adj.one,moment_add,Complex.add_re,mean ht g h,moment_smul,
    moment_one (ht.1.rep q),show pull q ω [] = 1 from ht.1.unit,mul_one,Complex.intCast_re] at he
  exact he

end Tile
end Nematic
