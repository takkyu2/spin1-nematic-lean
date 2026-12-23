module

public import Nematic.ReflectUnit

/-!
# The BLBQ gain pays for all real one-site gradients
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace Nematic


namespace Mirror
open Matrix
variable {X I : Type} [Fintype X] [Fintype I]

def sqPair (ψ : Wave X) (x y : X) (a : Ind) :=
  prodMean ψ x y a a + prodMean ψ x y a a.swap +
  prodMean ψ x y a.swap a + prodMean ψ x y a.swap a.swap

def bare (t u : ℝ) (ψ : Wave X) (x y : X) :=
  -t * (∑ a, prodMean ψ x y a a) - u/2 * ∑ a, sqPair ψ x y a
def levy (t u : ℝ) (ψ : Wave X) (x y : X) :=
  (t+2*u)/2 * ∑ a, (siteMean ψ x a - siteMean ψ y a)^2
def cost (t u : ℝ) (ψ : Wave X) (x y : X) := bare t u ψ x y - levy t u ψ x y

theorem levy_nn {t u : ℝ} (ht : 0 ≤ t) (hu : 0 ≤ u) (ψ : Wave X) (x y : X) :
    0 ≤ levy t u ψ x y := by unfold levy; positivity

theorem sum_swap (f : Ind → ℝ) : ∑ a : Ind, f a.swap = ∑ a, f a :=
  Equiv.sum_comp (Equiv.prodComm _ _) _

theorem bare_comm (t u : ℝ) (ψ : Wave X) (x y : X) : bare t u ψ x y = bare t u ψ y x := by
  have he (a b : Ind) : prodMean ψ y x a b = prodMean ψ x y b.swap a.swap :=
    prod_swap ψ x y b.swap a.swap
  simp only [bare,sqPair,he,Prod.swap_swap,Finset.sum_add_distrib,
    sum_swap (fun a => prodMean ψ x y a a)]

theorem levy_comm (t u : ℝ) (ψ : Wave X) (x y : X) : levy t u ψ x y = levy t u ψ y x := by
  simp only [levy,sub_sq_comm (siteMean ψ x _) (siteMean ψ y _)]

theorem cost_comm (t u : ℝ) (ψ : Wave X) (x y : X) : cost t u ψ x y = cost t u ψ y x := by
  rw [cost,cost,bare_comm t u ψ x y,levy_comm t u ψ x y]

namespace Cut
variable (d : Cut X I)

theorem symm_diff (ψ : Wave X) (hm : mass ψ = 1) (i : I) (a : Ind) :
    2 * sqPair ψ (d.l i) (d.r i) a +
      4 * (siteMean ψ (d.l i) a - siteMean ψ (d.r i) a)^2 ≤
      sqPair (d.first ψ) (d.l i) (d.r i) a +
      sqPair (d.second ψ) (d.l i) (d.r i) a := by
  rw [d.mass_pack] at hm
  let A := unitOp i a + unitOp i a.swap
  have h := reflected_bound _ hm A A
  have e {m n : Type} [Fintype m] [Fintype n] (Z : Matrix m n ℂ)
      (B D : Matrix m m ℂ) (F : Matrix n n ℂ) :
      cross Z (B + D) F = cross Z B F + cross Z D F := by
    simp [cross,Matrix.add_mul]
  have f {m n : Type} [Fintype m] [Fintype n] (Z : Matrix m n ℂ)
      (B : Matrix m m ℂ) (D F : Matrix n n ℂ) :
      cross Z B (D + F) = cross Z B D + cross Z B F := by
    simp [cross,Matrix.mul_add,Matrix.add_mul]
  have hl := site_swap ψ (d.l i) a
  have hr := site_swap ψ (d.r i) a
  simp only [A,e,f,sqPair,d.both,d.mean_l,d.mean_r,pack_first,pack_second] at h hl hr ⊢
  rw [hl,hr] at h
  linarith

theorem through {t K : ℝ} (ht : 0 ≤ t) (hk : 0 ≤ K) (ψ : Wave X) (hm : mass ψ = 1)
    (i : I) : cost t K (d.first ψ) (d.l i) (d.r i) +
        cost t K (d.second ψ) (d.l i) (d.r i) ≤ 2 * cost t K ψ (d.l i) (d.r i) ∧
      bare t K (d.first ψ) (d.l i) (d.r i) + bare t K (d.second ψ) (d.l i) (d.r i) ≤
        2 * cost t K ψ (d.l i) (d.r i) := by
  suffices h : bare t K (d.first ψ) (d.l i) (d.r i) + bare t K (d.second ψ) (d.l i) (d.r i) ≤
        2 * cost t K ψ (d.l i) (d.r i) by
    exact ⟨(add_le_add (sub_le_self _ (levy_nn ht hk _ _ _))
      (sub_le_self _ (levy_nn ht hk _ _ _))).trans h,h⟩
  have h₁ := Finset.sum_le_sum (s := Finset.univ) fun a _ => d.diff ψ hm i a a
  have h₂ := Finset.sum_le_sum (s := Finset.univ) fun a _ => d.symm_diff ψ hm i a
  simp only [Finset.sum_add_distrib,← Finset.mul_sum] at h₁ h₂
  unfold cost bare levy
  linarith only [mul_le_mul_of_nonneg_left h₁ ht,mul_le_mul_of_nonneg_left h₂ hk]

theorem inside (t K : ℝ) (ψ : Wave X) {i j : I} (_h : i ≠ j) :
    bare t K (d.first ψ) (d.l i) (d.l j) = bare t K ψ (d.l i) (d.l j) ∧
    bare t K (d.first ψ) (d.r i) (d.r j) = bare t K ψ (d.l i) (d.l j) ∧
    bare t K (d.second ψ) (d.l i) (d.l j) = bare t K ψ (d.r i) (d.r j) ∧
    bare t K (d.second ψ) (d.r i) (d.r j) = bare t K ψ (d.r i) (d.r j) ∧
    cost t K (d.first ψ) (d.l i) (d.l j) = cost t K ψ (d.l i) (d.l j) ∧
    cost t K (d.first ψ) (d.r i) (d.r j) = cost t K ψ (d.l i) (d.l j) ∧
    cost t K (d.second ψ) (d.l i) (d.l j) = cost t K ψ (d.r i) (d.r j) ∧
    cost t K (d.second ψ) (d.r i) (d.r j) = cost t K ψ (d.r i) (d.r j) := by
  simp only [cost,bare,levy,sqPair,d.pair_l,d.pair_r,d.mean_l,d.mean_r,
    pack_first,pack_second,cross_left',cross_right',cross_left,cross_right,and_self]

end Cut
end Mirror
end Nematic
