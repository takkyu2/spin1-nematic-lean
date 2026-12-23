module

public import Nematic.Local

/-!
# Cartesian spin-one algebra and the exact BLBQ bond
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace Nematic

open Matrix

section Cartesian

theorem spin_hermitian (a : C) : (spin a)ᴴ = spin a := by
  simp [spin,Matrix.conjTranspose_sub,← Matrix.single_neg]
  abel

set_option maxHeartbeats 1000000 in
theorem spin_product (a b : C) :
    spin a * spin b = (if a = b then (1 : Mat) else 0) - Matrix.single b a 1 := by
  rw [← Matrix.sum_single_one]
  fin_cases a <;> fin_cases b <;>
    norm_num [spin, C, sub_mul, mul_sub, Fin.sum_univ_three, Complex.I_mul_I, ← Matrix.single_neg] <;>
    abel

theorem spin_casimir : ∑ a : C, spin a * spin a = (2 : Mat) := by
  simp [spin_product, Finset.sum_sub_distrib, Matrix.sum_single_one, C]
  norm_num

theorem quad_formula (a b : C) : quad a b =
    (if a = b then (2/3 : ℂ) else 0) • (1 : Mat) - single a b 1 - single b a 1 := by
  rw [quad,spin_product,spin_product]
  by_cases h : a = b
  · subst b
    simp only [ite_true]
    have he : (1 : Mat) + 1 - (4/3 : ℂ) • (1 : Mat) = (2/3 : ℂ) • (1 : Mat) := by
      rw [show (1 : Mat) + 1 = (1+1 : ℂ) • (1 : Mat) by rw [add_smul,one_smul],
        ← sub_smul, show (1+1-4/3 : ℂ) = 2/3 by norm_num]
    rw [← he]
    abel
  · simp only [ite_eq_right h,ite_eq_right (Ne.symm h),zero_smul]
    abel

theorem quad_hermitian (a b : C) : (quad a b)ᴴ = quad a b := by
  simp only [quad,conjTranspose_sub,conjTranspose_add,conjTranspose_mul,spin_hermitian,
    conjTranspose_smul,conjTranspose_one,add_comm]
  split <;> simp

end Cartesian

section Embedding
variable {X : Type} [Fintype X] {x y : X}

theorem units_mul (x : X) (a b c d : C) :
    unitOp x (a,b) * unitOp x (c,d) = if b=c then unitOp x (a,d) else 0 := by
  apply Matrix.ext_iff_mulVec.mpr
  intro ψ
  funext σ
  rw [← mulVec_mulVec,unitOp_apply,unitOp_apply]
  by_cases h : b = c <;> simp [h,unitOp_apply]

theorem units_sum (x : X) : (∑ a : C, unitOp x (a,a)) = 1 := by
  apply Matrix.ext_iff_mulVec.mpr
  intro ψ
  funext σ
  simp [sum_mulVec,unitOp_apply]

omit [Fintype X] in
theorem put_single (x : X) (a b : C) (c : ℂ) :
    put x (single a b c) = c • unitOp x (a,b) := by
  simp [put,Fintype.sum_prod_type, Matrix.single_apply,ite_and,ite_smul]

omit [Fintype X] in
theorem put_sub (x : X) (A B : Mat) : put x (A-B) = put x A - put x B := by
  simp [put,sub_smul,Finset.sum_sub_distrib]

theorem put_one (x : X) : put x 1 = 1 := by
  simp [put,Fintype.sum_prod_type,Matrix.one_apply,ite_smul,units_sum]

theorem put_adj (x : X) (A : Mat) : (put x A)ᴴ = put x Aᴴ := by
  simp only [put,Fintype.sum_prod_type,conjTranspose_sum,conjTranspose_smul,unitOp_adj,
    Prod.swap_prod_mk,conjTranspose_apply]
  rw [Finset.sum_comm]

theorem put_mul (x : X) (A B : Mat) : put x (A*B) = put x A * put x B := by
  simp only [put,Fintype.sum_prod_type,Matrix.mul_apply,Finset.sum_smul,Finset.sum_mul]
  simp only [Finset.mul_sum,smul_mul_assoc,mul_smul_comm,units_mul,smul_ite,smul_zero,smul_smul]
  apply Finset.sum_congr rfl
  intro i _
  rw [Finset.sum_comm]
  simp [mul_comm]

theorem put_comm (h : x ≠ y) (A B : Mat) : Commute (put x A) (put y B) := by
  apply Commute.sum_left
  intro i _
  apply Commute.smul_left
  apply Commute.sum_right
  intro j _
  exact Commute.smul_right (unitOp_commute h i j) _

theorem put_pair (m : Table X) (hm : Rep m) (x y : X) (A B : Mat) :
    moment m (put x A * put y B) = two m x y A B := by
  have he (i j : Ind) : moment m (unitOp x i * unitOp y j) = m [(x,i),(y,j)] := by
    simpa using hm.word [(x,i),(y,j)]
  simp only [put,two,Finset.sum_mul,Finset.mul_sum,smul_mul_assoc,mul_smul_comm,moment_sum,
    moment_smul,he,mul_assoc]
  rw [Finset.sum_comm]
  simp only [mul_left_comm]

theorem dot_hermitian (h : x ≠ y) : (dotSpin x y)ᴴ = dotSpin x y := by
  simp only [dotSpin,conjTranspose_sum,conjTranspose_mul,put_adj,spin_hermitian]
  exact Finset.sum_congr rfl fun _ _ => (put_comm h _ _).eq.symm

def swapOp (x y : X) : Op X := ∑ a : C, ∑ b : C, unitOp x (a,b) * unitOp y (b,a)
def pairOp (x y : X) : Op X := ∑ a : C, ∑ b : C, unitOp x (a,b) * unitOp y (a,b)

set_option maxHeartbeats 800000 in
theorem dot_eq (x y : X) : dotSpin x y = swapOp x y - pairOp x y := by
  simp only [dotSpin,swapOp,pairOp,spin,put_sub,put_single,sub_mul,mul_sub]
  simp only [smul_mul_assoc,mul_smul_comm,smul_smul,Complex.I_mul_I,neg_smul,one_smul,C,Fin.sum_univ_three]
  norm_num
  abel

theorem dot_sq (h : x ≠ y) : dotSpin x y ^ 2 = 1 + pairOp x y := by
  have hh (a b : C) : put x (spin a) * put y (spin a) * (put x (spin b) * put y (spin b)) =
      put x (spin a * spin b) * put y (spin a * spin b) := by
    rw [put_mul, put_mul, mul_assoc, ← mul_assoc (put y _), (put_comm h.symm _ _).eq]
    simp only [mul_assoc]
  have he (a b : C) :
      put x (spin a * spin b) * put y (spin a * spin b) =
      (if a=b then (1 : Op X) - unitOp x (a,a) - unitOp y (a,a) else 0)
        + unitOp x (b,a) * unitOp y (b,a) := by
    rw [spin_product,put_sub,put_sub,put_single,put_single,one_smul,one_smul]
    by_cases e : a = b
    · subst b
      simp only [ite_true,put_one,sub_mul,mul_sub,one_mul,mul_one]
      abel
    · simp [e,put]
  simp only [sq,dotSpin,Finset.sum_mul,Finset.mul_sum,hh,he,Finset.sum_add_distrib,
    Finset.sum_ite_eq',Finset.mem_univ,ite_true,Finset.sum_sub_distrib,units_sum]
  simp only [pairOp,Finset.sum_const,Finset.card_univ,C,Fintype.card_fin]
  abel

theorem hamiltonian_hermitian (J K : ℝ) {E : Bonds X} (h : Simple E) :
    (hamiltonian J K E).IsHermitian := by
  rw [Matrix.IsHermitian,hamiltonian,conjTranspose_sum]
  apply Finset.sum_congr rfl
  intro e he
  simp only [conjTranspose_sub,conjTranspose_smul,Complex.star_def,Complex.conj_ofReal,sq,
    conjTranspose_mul,dot_hermitian (h e he).1]

theorem moment_units {m : Table X} (hm : Rep m) (x y : X) (i j : Ind) :
    moment m (unitOp x i * unitOp y j) = m [(x,i),(y,j)] := by
  simpa using hm.word [(x,i),(y,j)]

theorem moment_one {m : Table X} (hm : Rep m) : moment m 1 = m [] := hm.word []

theorem score_eq (J K : ℝ) {E : Bonds X} (h : Simple E) (m : Table X) (hm : Rep m) :
    score J K E m = -(moment m (hamiltonian J K E)).re := by
  rw [hamiltonian,moment_sum,Complex.re_sum,← Finset.sum_neg_distrib]
  apply Finset.sum_congr rfl
  intro e he
  rw [dot_sq (h e he).1,dot_eq]
  simp only [gain,swapOp,pairOp,moment_sub,moment_smul,moment_add,moment_one hm,moment_sum,
    moment_units hm,Complex.sub_re,Complex.add_re,Complex.mul_re,Complex.ofReal_re,
    Complex.ofReal_im,zero_mul,sub_zero,Complex.re_sum,Finset.sum_add_distrib,
    ← Finset.mul_sum]
  ring

end Embedding

end Nematic
