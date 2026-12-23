module

public import Nematic.Splitting

/-!
# Matrix units are spanned by Hermitian involutions
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace Nematic


open Matrix

def signFlip (a : C) : Mat := 1 - single a a 1 - single a a 1

def signSwap (a b : C) (z : ℂ) : Mat :=
  1 - single a a 1 - single b b 1 + single a b z + single b a (conj z)

theorem mirror_flip (a : C) : Mirror (signFlip a) := by
  constructor
  · simp [signFlip]
  · simp [signFlip,mul_sub,sub_mul]

theorem mirror_swap {a b : C} (h : a ≠ b) {z : ℂ} (hz : z * conj z = 1) :
    Mirror (signSwap a b z) := by
  constructor
  · simp [signSwap]
    abel
  · have hz' : conj z * z = 1 := (mul_comm _ _).trans hz
    simp [signSwap,add_mul,mul_add,mul_sub,sub_mul,h,h.symm,hz,hz']

variable {V : Type} {M : Joint V} {S : Set (Table V)} {U : Ultrafilter V}

def factorErr (M : Joint V) (w : Word V) (l : List Ind) (i : Ind) :=
  M w (l ++ [i]) - M [] [i] * M w l

def errorSum (M : Joint V) (w : Word V) (l : List Ind) (A : Mat) :=
  push A M w l - push A M [] [] * M w l

theorem error_sub (M : Joint V) (w : Word V) (l : List Ind) (A B : Mat) :
    errorSum M w l (A-B) = errorSum M w l A - errorSum M w l B := by
  simp only [errorSum,push_sub,Pi.sub_apply]
  ring

theorem error_add (M : Joint V) (w : Word V) (l : List Ind) (A B : Mat) :
    errorSum M w l (A+B) = errorSum M w l A + errorSum M w l B := by
  simp only [errorSum,push_add,Pi.add_apply]
  ring

theorem error_single (M : Joint V) (w : Word V) (l : List Ind) (i j : C) (z : ℂ) :
    errorSum M w l (single i j z) = z * factorErr M w l (i,j) := by
  simp [errorSum,push_apply,factorErr,Fintype.sum_prod_type,Matrix.single_apply,ite_and,ite_mul]
  ring

theorem factor_err_zero (w : Word V) (l : List Ind)
    (h : ∀ A, Mirror A → errorSum M w l A = 0) (i : Ind) : factorErr M w l i = 0 := by
  have hi : errorSum M w l 1 = 0 := h _ ⟨conjTranspose_one,mul_one _⟩
  have hd (a : C) : factorErr M w l (a,a) = 0 := by
    have he := h _ (mirror_flip a)
    rw [signFlip,error_sub,error_sub,hi,error_single] at he
    linear_combination -he / 2
  rcases i with ⟨a,b⟩
  by_cases e : a = b
  · exact e ▸ hd _
  have hf (z : ℂ) (hz : z * conj z = 1) :
      z * factorErr M w l (a,b) + conj z * factorErr M w l (b,a) = 0 := by
    have he := h _ (mirror_swap e hz)
    simpa only [signSwap,error_add,error_sub,hi,error_single,hd,mul_zero,sub_zero,zero_add] using he
  have hr := hf 1 (by simp)
  have hc := hf Complex.I (by simp)
  simp only [map_one,one_mul,Complex.conj_I,neg_mul] at hr hc
  have hd' : factorErr M w l (a,b) = factorErr M w l (b,a) :=
    mul_left_cancel₀ Complex.I_ne_zero (sub_eq_zero.mp (by simpa [sub_eq_add_neg] using hc))
  rw [← hd'] at hr
  linear_combination hr / 2

def ProductForm (M : Joint V) := ∀ w l, M w l = M w [] * (l.map fun i => M [] [i]).prod

theorem Stable.product (hs : ∀ η ∈ S, Local η) (h : Stable U S)
    (hm : M ∈ (slab U S).extremePoints ℝ) : ProductForm M := by
  intro w l
  induction l using List.reverseRecOn with
  | nil => simp
  | append_singleton l i ih =>
    have he : factorErr M w l i = 0 := factor_err_zero w l
      (fun A ha => sub_eq_zero.mpr (h.mirror hs hm ha w l)) i
    rw [show M w (l ++ [i]) = _ from sub_eq_zero.mp he,ih,List.map_append,List.prod_append]
    simp [mul_comm,mul_left_comm]

theorem ProductForm.push (h : ProductForm M) (A : Mat) :
    Nematic.push A M = (∑ i : Ind, A i.1 i.2 * M [] [i]) • M := by
  funext w l
  simp only [push_apply,Pi.smul_apply,smul_eq_mul,Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro i _
  rw [h w (l ++ [i]),h w l,List.map_append,List.prod_append]
  simp [mul_comm,mul_left_comm,mul_assoc]

end Nematic
