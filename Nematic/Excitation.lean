module

public import Nematic.Kick

/-!
# The two parity channels in the quadrupolar double commutator
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace Nematic


open Matrix
variable {X : Type} [Fintype X] {x y : X} {m : Table X}

theorem put_remote {z : X} (hx : z ≠ x) (hy : z ≠ y) (A : Mat) (f : C → C → Ind) :
    Commute (put z A) (∑ i, ∑ j, unitOp x (i,j) * unitOp y (f i j)) := by
  apply Commute.sum_left
  intro a _
  apply Commute.smul_left
  apply Commute.sum_right
  intro i _
  apply Commute.sum_right
  intro j _
  exact Commute.mul_right (unitOp_commute hx _ _) (unitOp_commute hy _ _)

theorem kick_swap (h : x ≠ y) (f : X → ℝ) (a b : C) :
    kick (smear f (quad a b)) (swapOp x y) =
    ((f x - f y : ℝ) : ℂ)^2 • kick (symUnit x a b) (swapOp x y) := by
  have he : Commute (((1:ℝ):ℂ) • put x (quad a b) + put y (quad a b)) (swapOp x y) := by
    rw [Complex.ofReal_one,one_smul,put_quad,put_quad,sub_add_sub_comm]
    exact (((Commute.one_left _).smul_left _).add_left
      ((Commute.one_left _).smul_left _)).sub_left (swap_symUnit h a b)
  rw [kick_edge h f _ _ _ he (fun z hx hy => put_remote hx hy _ (fun i j => (j,i))),
    remove_constant,one_mul]

theorem kick_pair (h : x ≠ y) (f : X → ℝ) (a b : C) :
    kick (smear f (quad a b)) (pairOp x y) =
    ((f x + f y : ℝ) : ℂ)^2 • kick (symUnit x a b) (pairOp x y) := by
  have he : Commute (((-1:ℝ):ℂ) • put x (quad a b) + put y (quad a b)) (pairOp x y) := by
    rw [Complex.ofReal_neg,Complex.ofReal_one,neg_smul,one_smul,put_quad,put_quad]
    convert pair_symUnit h a b using 1
    abel
  rw [kick_edge h f _ _ _ he (fun z hx hy => put_remote hx hy _ (fun i j => (i,j))),
    remove_constant,neg_one_mul,sub_neg_eq_add]

theorem kick_expand (U H : Op X) :
    kick U H = (2:ℂ) • (U * H * U) - (H * (U * U) + U * U * H) := by
  rw [kick,two_smul]
  noncomm_ring

def exchangeLoss (H G : Op X) := (2:ℂ) • (G + 1) - (8:ℂ) • H

theorem kick_sum (x : X) (H G : Op X)
    (hg : (∑ a, ∑ b, symUnit x a b * H * symUnit x a b) = (2:ℂ) • (G + 1)) :
    (∑ a, ∑ b, kick (symUnit x a b) H) = (2:ℂ) • exchangeLoss H G := by
  simp only [kick_expand,Finset.sum_sub_distrib,Finset.sum_add_distrib,← Finset.smul_sum]
  rw [hg]
  simp only [← Finset.mul_sum,← Finset.sum_mul,sym_square,Matrix.mul_smul,Matrix.smul_mul,
    Matrix.one_mul,Matrix.mul_one,exchangeLoss]
  module

theorem kick_h (h : x ≠ y) (U : Op X) (J K : ℝ) :
    kick U ((J:ℂ) • dotSpin x y - (K:ℂ) • dotSpin x y ^ 2) =
      (J:ℂ) • kick U (swapOp x y) - ((K+J:ℝ):ℂ) • kick U (pairOp x y) := by
  rw [dot_sq h,dot_eq,Complex.ofReal_add]
  simp only [kick,Matrix.mul_sub,Matrix.sub_mul,Matrix.add_mul,Matrix.mul_add,
    Matrix.smul_mul,Matrix.mul_smul,Matrix.mul_one,Matrix.one_mul]
  module

theorem excitation_edge (h : x ≠ y) (J K : ℝ) (f : X → ℝ) :
    (∑ a, ∑ b, excitation (smear f (quad a b))
      ((J:ℂ) • dotSpin x y - (K:ℂ) • dotSpin x y ^ 2)) =
    ((J * (f x - f y)^2 : ℝ) : ℂ) • exchangeLoss (swapOp x y) (pairOp x y) -
    (((K+J) * (f x + f y)^2 : ℝ) : ℂ) • exchangeLoss (pairOp x y) (swapOp x y) := by
  simp only [kick_eq (smear_herm _ (quad_hermitian _ _)),kick_h h,kick_pair h,kick_swap h,
    Finset.sum_sub_distrib,← Finset.smul_sum]
  rw [kick_sum x _ _ (sym_swap_between h),kick_sum x _ _ (sym_pair_between h)]
  push_cast
  module

end Nematic
