module

public import Nematic.Products

/-!
# The rephased magnetic basis, with rational real and imaginary parts
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace Nematic


namespace Angular
open Matrix

def bar (a : C) : C := ⟨2-a.val,by omega⟩

@[simp] theorem bar_bar (a : C) : bar (bar a) = a := by fin_cases a <;> rfl

def basis : Mat :=
  !![(1+Complex.I)/2,0,(1-Complex.I)/2;
     (1-Complex.I)/2,0,(1+Complex.I)/2;
     0,1,0]

theorem bar_two : conj (2:ℂ) = 2 := by
  rw [show (2:ℂ) = 1+1 by norm_num,map_add,map_one]

theorem col (a b : C) :
    ∑ i, conj (basis i a) * basis i b = if a=b then 1 else 0 := by
  fin_cases a <;> fin_cases b <;>
    norm_num [basis,C,Fin.sum_univ_three,bar_two] <;> ring_nf <;> norm_num

theorem reflected (i a : C) : basis i (bar a) = conj (basis i a) := by
  fin_cases i <;> fin_cases a <;> norm_num [basis,bar,C,sub_eq_add_neg,bar_two]

theorem col_pair (a b : C) :
    ∑ i, basis i a * basis i b = if bar a=b then 1 else 0 := by
  simpa only [reflected,starRingEnd_self_apply] using col (bar a) b

theorem col_dual (a b : C) :
    ∑ i, conj (basis i a) * conj (basis i b) = if bar a=b then 1 else 0 := by
  simpa [map_sum] using congrArg (starRingEnd ℂ) (col_pair a b)

theorem unitary : basisᴴ * basis = 1 := by
  apply Matrix.ext; intro i j
  simpa only [Matrix.mul_apply,Matrix.conjTranspose_apply,Complex.star_def,Matrix.one_apply] using col i j

def blade (a : Ind) : Mat := basisᴴ * single a.1 a.2 1 * basis

theorem entry (a : Ind) (i j : C) :
    blade a i j = conj (basis a.1 i) * basis a.2 j := by
  simp [blade,Matrix.mul_apply,Matrix.single_apply,ite_and,mul_ite,ite_mul]

theorem blade_pair (i j : Ind) :
    ∑ a : Ind, blade a i.1 i.2 * blade a j.1 j.2 =
      if (bar i.1,bar i.2) = j then 1 else 0 := by
  rw [Fintype.sum_prod_type]
  simp only [entry,mul_mul_mul_comm (conj (basis _ i.1)) (basis _ i.2)
    (conj (basis _ j.1)) (basis _ j.2),← Finset.mul_sum,← Finset.sum_mul,col_pair,col_dual]
  simp [Prod.ext_iff,ite_and]
  split_ifs <;> rfl

theorem blade_swap (i j : Ind) :
    ∑ a : Ind, blade a i.1 i.2 * blade a.swap j.1 j.2 =
      if i.swap = j then 1 else 0 := by
  have he (a b : C) :
      blade (a,b) i.1 i.2 * blade (b,a) j.1 j.2 =
      (conj (basis a i.1) * basis a j.2) * (conj (basis b j.1) * basis b i.2) := by
    simp only [entry]; ring
  rw [Fintype.sum_prod_type]
  simp only [Prod.swap_prod_mk,he,← Finset.mul_sum,← Finset.sum_mul,col]
  simp only [Prod.ext_iff,Prod.fst_swap,Prod.snd_swap,eq_comm (a:=j.1),ite_and]
  split_ifs <;> simp

variable {X : Type} [Fintype X]

structure Change (V : Op X) : Prop where
  gate : IsGate V
  sites : ∀ i a, act V (unitOp i a) = put i (blade a)

theorem change (X : Type) [Fintype X] : ∃ V : Op X, Change V := by
  have hg (i : X) : IsGate (put i basis) := by
    rw [IsGate,put_adj,← put_mul,unitary,put_one]
  obtain ⟨V,hv,he⟩ := pack_gates _ hg Finset.univ
  refine ⟨V,hv,?_⟩
  intro i a
  have hd : unitOp i a = put i (Matrix.single a.1 a.2 1) := by simp [put_single]
  have hf : act (put i basis) (unitOp i a) = put i (blade a) := by
    rw [act,hd,put_adj,← put_mul,← put_mul]; rfl
  rw [he i _ (fun j hj => ⟨hd.symm ▸ put_comm (Ne.symm hj) _ _,by rw [hf]; exact put_comm hj.symm _ _⟩)]
  simp [hf]

def anti (x y : X) : Op X :=
  ∑ a : C, ∑ b : C, unitOp x (a,b) * unitOp y (bar a,bar b)

theorem Change.bond {V : Op X} (h : Change V) (x y : X) (f g : Ind → Ind)
    (hg : ∀ i j : Ind, ∑ a : Ind, blade a i.1 i.2 * blade (f a) j.1 j.2 =
      if g i=j then 1 else 0) :
    act V (∑ a : Ind, unitOp x a * unitOp y (f a)) =
      ∑ i : Ind, unitOp x i * unitOp y (g i) := by
  simp only [act_sum,h.gate.act_mul,h.sites,put]
  simp_rw [Finset.sum_mul]
  simp_rw [Finset.mul_sum]
  simp only [smul_mul_assoc,mul_smul_comm,smul_smul,
    mul_comm (blade (f _) _ _) (blade _ _ _)]
  calc
    _ = ∑ i : Ind, ∑ j : Ind, ∑ a : Ind,
        (blade a i.1 i.2 * blade (f a) j.1 j.2) • (unitOp x i * unitOp y j) := by
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun _ _ => Finset.sum_comm
    _ = _ := by simp [← Finset.sum_smul,hg,ite_smul]

theorem Change.swap {V : Op X} (h : Change V) (x y : X) : act V (swapOp x y) = swapOp x y := by
  simpa only [Fintype.sum_prod_type,Prod.swap_prod_mk,swapOp] using
    h.bond x y Prod.swap Prod.swap blade_swap

theorem Change.pair {V : Op X} (h : Change V) (x y : X) : act V (pairOp x y) = anti x y := by
  simpa only [Fintype.sum_prod_type,id_eq,pairOp,anti] using
    h.bond x y id (fun i => (bar i.1,bar i.2)) blade_pair

end Angular
end Nematic
