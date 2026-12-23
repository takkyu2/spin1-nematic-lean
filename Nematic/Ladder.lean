module

public import Nematic.Products

/-!
# Total spin and exact integer magnetic weights
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace Nematic


namespace Angular
open Matrix

variable {X : Type} [Fintype X]

def level (σ : Config X) : ℤ := ∑ i, ((σ i).val - 1 : ℤ)

def up (x : X) : Op X := unitOp x (1,0) - unitOp x (2,1)
def polar (x : X) : Op X := unitOp x (2,2) - unitOp x (0,0)
def raiseOp (X : Type) [Fintype X] : Op X := ∑ x, up x
def zOp (X : Type) [Fintype X] : Op X := ∑ x, polar x

theorem up_rel (x : X) :
    up x * (up x)ᴴ - (up x)ᴴ * up x = polar x ∧
    polar x * up x - up x * polar x = up x := by
  simp [up,polar,conjTranspose_sub,unitOp_adj,Matrix.sub_mul,Matrix.mul_sub,units_mul,
    show (2:C) ≠ 1 by decide]
  constructor <;> abel

theorem remote {x y : X} (h : x ≠ y) :
    Commute (up x) (up y)ᴴ ∧ Commute (polar x) (up y) := by
  simp only [up,polar,conjTranspose_sub,unitOp_adj]
  constructor <;> apply Commute.sub_left <;> apply Commute.sub_right <;> exact unitOp_commute h _ _

theorem totals (A B D : X → Op X)
    (ht : ∀ x, A x * B x - B x * A x = D x) (hc : ∀ x y, x ≠ y → Commute (A x) (B y)) :
    (∑ x, A x) * (∑ y, B y) - (∑ y, B y) * (∑ x, A x) = ∑ x, D x := by
  rw [Finset.sum_mul,Finset.mul_sum,← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [Finset.mul_sum,Finset.sum_mul,← Finset.sum_sub_distrib,← ht x]
  exact Finset.sum_eq_single_of_mem x (Finset.mem_univ _)
    (fun y _ hy => sub_eq_zero.mpr (hc _ _ hy.symm).eq)

theorem raise_rel (X : Type) [Fintype X] :
    raiseOp X * (raiseOp X)ᴴ - (raiseOp X)ᴴ * raiseOp X = zOp X ∧
    zOp X * raiseOp X - raiseOp X * zOp X = raiseOp X := by
  simp only [raiseOp,zOp,conjTranspose_sum]
  exact ⟨totals up _ polar (fun x => (up_rel x).1) (fun _ _ h => (remote h).1),
    totals polar up up (fun x => (up_rel x).2) (fun _ _ h => (remote h).2)⟩

theorem z_star (X : Type) [Fintype X] : (zOp X)ᴴ = zOp X := by
  simp [zOp,polar,conjTranspose_sum,conjTranspose_sub,unitOp_adj]

theorem z_mul (ψ : Wave X) (σ : Config X) :
    (zOp X *ᵥ ψ) σ = (level σ:ℂ) * ψ σ := by
  simp only [zOp,Matrix.sum_mulVec,Finset.sum_apply,level,Int.cast_sum,Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [polar,Matrix.sub_mulVec,Pi.sub_apply,unitOp_apply]
  have hh (a : C) : (if σ i = a then ψ (Function.update σ i a) else 0) =
      if σ i = a then ψ σ else 0 := by
    split
    · subst a; simp
    · rfl
  rw [hh,hh]
  generalize σ i = c
  fin_cases c <;> norm_num

theorem z_diag (X : Type) [Fintype X] :
    zOp X = Matrix.diagonal fun σ => (level σ:ℂ) := by
  apply Matrix.ext_iff_mulVec.mpr
  intro ψ
  funext σ
  rw [z_mul,Matrix.mulVec_diagonal]

end Angular
end Nematic
