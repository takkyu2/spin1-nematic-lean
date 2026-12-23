module

public import Nematic.FirstMoment

/-!
# Quadrupole frame and the exchange and pair operators
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace Nematic


open Matrix
variable {X : Type} [Fintype X] {x y : X}

theorem quad_real (a b i j : C) : (quad a b i j).im = 0 := by
  rw [quad_formula]
  simp [Matrix.single_apply]
  split_ifs <;> norm_num [Matrix.one_apply,apply_ite Complex.im]

theorem frame_size : ∑ a : C, ∑ b : C, rSize (quad a b) = 20 := by
  have he (a b : C) : rSize (quad a b) = if a=b then 8/3 else 2 := by
    fin_cases a <;> fin_cases b <;>
      norm_num [rSize,Fintype.sum_prod_type,quad_formula,C,Fin.sum_univ_three,
        Matrix.single_apply,Matrix.one_apply,smul_eq_mul]
  simp [he,C,Fin.sum_univ_three]
  norm_num

omit [Fintype X] in
theorem put_smul (x : X) (c : ℂ) (A : Mat) : put x (c • A) = c • put x A := by
  simp [put,Finset.smul_sum,smul_smul]

def symUnit (x : X) (a b : C) := unitOp x (a,b) + unitOp x (b,a)
def qConst (a b : C) : ℂ := if a=b then 2/3 else 0

theorem put_quad (x : X) (a b : C) :
    put x (quad a b) = qConst a b • (1 : Op X) - symUnit x a b := by
  rw [quad_formula,put_sub,put_sub,put_smul,put_one,put_single,put_single,
    one_smul,one_smul,sub_sub,symUnit,qConst]

theorem symUnit_comm (h : x ≠ y) (a b c d : C) :
    Commute (symUnit x a b) (symUnit y c d) := by
  unfold symUnit
  apply Commute.add_left <;> apply Commute.add_right <;> exact unitOp_commute h _ _

theorem sym_square (x : X) :
    (∑ a, ∑ b, symUnit x a b * symUnit x a b) = (8:ℂ) • (1 : Op X) := by
  have he (a b) : symUnit x a b * symUnit x a b =
      unitOp x (a,a) + unitOp x (b,b) +
        (if a=b then unitOp x (a,a) + unitOp x (a,a) else 0) := by
    simp only [symUnit,Matrix.add_mul,Matrix.mul_add,units_mul,ite_true]
    by_cases h : a=b
    · subst b; simp
    · simp [h,Ne.symm h,add_comm]
  simp only [he,Finset.sum_add_distrib,Finset.sum_const,Finset.card_univ,
    show Fintype.card C = 3 from rfl,Finset.sum_ite_eq,Finset.mem_univ,ite_true,
    units_sum,← Finset.smul_sum]
  module

theorem sym_pair (x y : X) :
    (∑ a, ∑ b, symUnit x a b * symUnit y a b) =
      (2:ℂ) • (swapOp x y + pairOp x y) := by
  have he (f : C → C → Op X) : (∑ a, ∑ b, (f a b + f b a)) = (2:ℂ) • ∑ a, ∑ b, f a b := by
    simp only [Finset.sum_add_distrib,two_smul]
    rw [Finset.sum_comm (f := fun a b => f b a)]
  unfold swapOp pairOp
  rw [← Finset.sum_add_distrib]
  simp_rw [← Finset.sum_add_distrib]
  rw [← he]
  exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by
    simp only [symUnit,Matrix.add_mul,Matrix.mul_add]
    abel

theorem quad_pair (x y : X) :
    (∑ a, ∑ b, put x (quad a b) * put y (quad a b)) =
      (2:ℂ) • (swapOp x y + pairOp x y) - (4/3:ℂ) • (1 : Op X) := by
  have hdiag (z : X) : (∑ a : C, symUnit z a a) = (2:ℂ) • (1 : Op X) := by
    rw [two_smul]
    simp [symUnit,Finset.sum_add_distrib,units_sum]
  have he (a b) : put x (quad a b) * put y (quad a b) =
      symUnit x a b * symUnit y a b +
        if a=b then (4/9:ℂ) • (1 : Op X) - (2/3:ℂ) • (symUnit x a a + symUnit y a a)
        else 0 := by
    rw [put_quad,put_quad]
    by_cases h : a=b
    · subst b
      simp only [qConst,ite_true,Matrix.mul_sub,Matrix.sub_mul,Matrix.smul_mul,
        Matrix.mul_smul,Matrix.one_mul,Matrix.mul_one]
      module
    · simp [qConst,h]
  simp only [he,Finset.sum_add_distrib,sym_pair,Finset.sum_ite_eq,Finset.mem_univ,
    ite_true,Finset.sum_sub_distrib,Finset.sum_const,Finset.card_univ,← Finset.smul_sum,
    hdiag,show Fintype.card C = 3 from rfl]
  module

end Nematic
