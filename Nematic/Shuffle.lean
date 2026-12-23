module

public import Nematic.Geometry

/-!
# Covariance under permutations of sites and spin reversal
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace Nematic


namespace Tile
open Matrix Stencil Angular

variable {X : Type}

def spinFlip : Equiv.Perm C := ⟨bar,bar,bar_bar,bar_bar⟩

def shuffle (g : Equiv.Perm X) (u : Equiv.Perm C) : Equiv.Perm (Config X) where
  toFun σ := fun i => u (σ (g i))
  invFun σ := fun i => u.symm (σ (g.symm i))
  left_inv σ := by funext i; simp
  right_inv σ := by funext i; simp

variable (g : Equiv.Perm X) (u : Equiv.Perm C)

theorem shuffled_unit (i : X) (a b : C) :
    (unitOp i (u a,u b)).submatrix (shuffle g u) (shuffle g u) =
    unitOp (g i) (a,b) := by
  ext σ τ
  have he : Function.update (shuffle g u σ) i (u b) =
      shuffle g u (Function.update σ (g i) b) := by
    funext j
    by_cases h : j = i
    · subst j; simp [shuffle]
    · simp [shuffle,h]
  simp only [submatrix_apply,unitOp,of_apply,he,(shuffle g u).injective.eq_iff]
  change (if u (σ (g i)) = u a ∧ _ then _ else _) = _
  simp

variable [Fintype X]

theorem shuffled_atom (hu : ∀ a, bar (u a) = u (bar a)) (p : Link X) :
    (atom p).submatrix (shuffle g u) (shuffle g u) = atom (onSite g p) := by
  have hs (F : C → C → Op X) :
      (∑ a, ∑ b, F a b).submatrix (shuffle g u) (shuffle g u) =
      ∑ a, ∑ b, (F (u a) (u b)).submatrix (shuffle g u) (shuffle g u) := by
    ext σ τ
    simp only [submatrix_apply,Matrix.sum_apply]
    exact ((Finset.sum_congr rfl fun i _ =>
      Equiv.sum_comp u (fun b => F (u i) b (shuffle g u σ) (shuffle g u τ))).trans
      (Equiv.sum_comp u (fun a => ∑ b, F a b (shuffle g u σ) (shuffle g u τ)))).symm
  rcases p with ⟨b,x,y⟩
  cases b <;> simp only [atom,onSite,Bool.false_eq_true,↓reduceIte,anti,swapOp]
  all_goals
    rw [hs]
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
    rw [← submatrix_mul_equiv _ _ _ (shuffle g u)]
    simp only [hu,shuffled_unit]

theorem shuffled_word (hu : ∀ a, bar (u a) = u (bar a)) (w : Chain X) :
    (word w).submatrix (shuffle g u) (shuffle g u) = word (rename g w) := by
  induction w with
  | nil => simp [word,rename,submatrix_one_equiv]
  | cons p w ih =>
    rw [show word (p::w) = atom p * word w by simp [word],← submatrix_mul_equiv _ _ _ (shuffle g u),ih,
      shuffled_atom g u hu]
    simp [word,rename]

variable {n : ℕ} (f : Equiv.Perm (Fin n))

def transport (f : Equiv.Perm (Fin n)) (l : Deck n) : Deck n :=
  l.map fun P => { P with sites := P.sites.trans f.toEmbedding }

theorem sub_add (A B : Op (Fin n)) (e : Equiv.Perm (Config (Fin n))) :
    (A+B).submatrix e e = A.submatrix e e + B.submatrix e e := rfl

theorem sub_scale (c : ℂ) (A : Op (Fin n)) (e : Equiv.Perm (Config (Fin n))) :
    (c • A).submatrix e e = c • A.submatrix e e := rfl

theorem shuffled_piece (hu : ∀ a, bar (u a) = u (bar a)) (p : Four ↪ Fin n) (ts : List Term) :
    (extendOp p (matrix ts)).submatrix (shuffle f u) (shuffle f u) =
    extendOp (p.trans f.toEmbedding) (matrix ts) := by
  induction ts with
  | nil =>
    have he (e : Four ↪ Fin n) : extendOp e 0 = 0 := by ext; simp [extendOp]
    simp [matrix,he]
  | cons t ts ih =>
    rw [show matrix (t::ts) = term t + matrix ts by simp [matrix],extend_add,
      sub_add,ih,extend_add,term_eq,term_eq,sub_scale,sub_add,
      ← conjTranspose_submatrix,shuffled_word f u hu,placed,rename_comp]
    rfl

theorem shuffled (hu : ∀ a, bar (u a) = u (bar a)) (l : Deck n) :
    (operator l).submatrix (shuffle f u) (shuffle f u) = operator (transport f l) := by
  induction l with
  | nil => simp [operator,transport]
  | cons P l ih =>
    rw [show operator (P::l) = P.op + operator l by simp [operator],sub_add,ih,
      Piece.op,shuffled_piece u f hu]
    simp [operator,transport,Piece.op]

end Tile
end Nematic
