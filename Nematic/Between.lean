module

public import Nematic.Frame

/-!
# Symmetric probes on one end of a bond
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace Nematic


open Matrix
variable {X : Type} [Fintype X] {x y : X}

theorem pair_symm (h : x ≠ y) : pairOp y x = pairOp x y := by
  simp only [pairOp,unitOp_commute h.symm]

theorem swap_symm (h : x ≠ y) : swapOp y x = swapOp x y := by
  simp only [swapOp,unitOp_commute h.symm]
  rw [Finset.sum_comm]

theorem move_swap (_h : x ≠ y) (a b : C) :
    unitOp x (a,b) * swapOp x y = swapOp x y * unitOp y (a,b) := by
  simp only [swapOp,Finset.sum_mul,Finset.mul_sum]
  simp only [← Matrix.mul_assoc (unitOp x (a,b)),Matrix.mul_assoc (unitOp x _) (unitOp y _),
    units_mul,ite_mul,mul_ite,Matrix.zero_mul,Matrix.mul_zero]
  simp

theorem move_pair (h : x ≠ y) (a b : C) :
    unitOp x (a,b) * pairOp x y = unitOp y (b,a) * pairOp x y := by
  simp only [pairOp,Finset.mul_sum,← Matrix.mul_assoc,unitOp_commute h.symm (b,a),
    Matrix.mul_assoc (unitOp x _) (unitOp y (b,a)),units_mul,ite_mul,mul_ite,
    Matrix.zero_mul,Matrix.mul_zero]
  simp

theorem pair_adj (x y : X) (h : x ≠ y) : (pairOp x y)ᴴ = pairOp x y := by
  simp only [pairOp,conjTranspose_sum,conjTranspose_mul,unitOp_adj,Prod.swap_prod_mk,
    unitOp_commute h.symm]
  rw [Finset.sum_comm]

theorem swap_symUnit (h : x ≠ y) (a b : C) :
    Commute (symUnit x a b + symUnit y a b) (swapOp x y) := by
  have ha (z w : X) (hne : z ≠ w) :
      symUnit z a b * swapOp z w = swapOp z w * symUnit w a b := by
    simp only [symUnit,Matrix.add_mul,Matrix.mul_add,move_swap hne]
  have hb := ha _ _ h.symm
  rw [swap_symm h] at hb
  show _ * _ = _ * _
  rw [Matrix.add_mul,ha _ _ h,hb,Matrix.mul_add,add_comm]

theorem pair_symUnit (h : x ≠ y) (a b : C) :
    Commute (symUnit x a b - symUnit y a b) (pairOp x y) := by
  have he : (symUnit x a b - symUnit y a b) * pairOp x y = 0 := by
    simp only [symUnit,Matrix.sub_mul,Matrix.add_mul,move_pair h]
    abel
  have ha (z : X) : (symUnit z a b)ᴴ = symUnit z a b := by
    simp [symUnit,unitOp_adj,add_comm]
  have hh := congrArg Matrix.conjTranspose he
  rw [conjTranspose_mul,conjTranspose_sub,ha,ha,pair_adj _ _ h,conjTranspose_zero] at hh
  exact he.trans hh.symm

theorem unit_between (h : x ≠ y) (a b c d : C) (f : C → C → Ind) :
    unitOp x (a,b) * (∑ i, ∑ j, unitOp x (i,j) * unitOp y (f i j)) * unitOp x (c,d) =
      unitOp x (a,d) * unitOp y (f b c) := by
  simp only [Finset.mul_sum,← Matrix.mul_assoc,units_mul,ite_mul,Matrix.zero_mul]
  simp
  simp only [Finset.sum_mul,Matrix.mul_assoc,unitOp_commute h.symm,
    ← Matrix.mul_assoc (unitOp x _),units_mul,ite_mul,Matrix.zero_mul]
  simp

theorem sym_between (h : x ≠ y) (f : C → C → Ind) :
    (∑ a, ∑ b, symUnit x a b * (∑ i, ∑ j, unitOp x (i,j) * unitOp y (f i j)) *
      symUnit x a b) =
    (2:ℂ) • ((∑ a, ∑ b, unitOp x (a,b) * unitOp y (f b a)) +
      ∑ a, ∑ b, unitOp x (a,a) * unitOp y (f b b)) := by
  have he (g : C → C → Op X) : (∑ a, ∑ b, g b a) = ∑ a, ∑ b, g a b := Finset.sum_comm
  simp only [symUnit,Matrix.add_mul,Matrix.mul_add,unit_between h,Finset.sum_add_distrib,
    he (fun a b => unitOp x (a,b) * unitOp y (f b a)),
    he (fun a b => unitOp x (a,a) * unitOp y (f b b)),two_smul]
  abel

theorem sym_swap_between (h : x ≠ y) :
    (∑ a, ∑ b, symUnit x a b * swapOp x y * symUnit x a b) =
    (2:ℂ) • (pairOp x y + 1) := by
  simpa only [swapOp,pairOp,← Finset.mul_sum,units_sum,Matrix.mul_one] using
    sym_between h (fun i j => (j,i))

theorem sym_pair_between (h : x ≠ y) :
    (∑ a, ∑ b, symUnit x a b * pairOp x y * symUnit x a b) =
    (2:ℂ) • (swapOp x y + 1) := by
  simpa only [swapOp,pairOp,← Finset.mul_sum,units_sum,Matrix.mul_one] using
    sym_between h (fun i j => (i,j))

end Nematic
