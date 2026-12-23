module

public import Nematic.Rows
public import Nematic.Form

/-!
# Local matrix elements of a layer of disjoint two-site gates
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace Nematic


namespace Strip
open Matrix

def bits (a b : C) : Config Bool := fun x => if x then b else a

def pairBits : Config Bool ≃ C × C where
  toFun s := (s false,s true)
  invFun x := bits x.1 x.2
  left_inv s := by ext i; cases i <;> rfl
  right_inv x := by rfl

def entry (A : Op Bool) (i j : Ind) : ℂ := A (bits i.1 j.1) (bits i.2 j.2)

theorem bits_word (s t : Config Bool) :
    wordOp (matrixWord s t) = unitOp false (s false,t false) * unitOp true (s true,t true) := by
  apply Matrix.ext_iff_mulVec.mpr
  intro ψ
  funext x
  have ha : ∀ i : Bool, i ∈ [false,true] := by decide
  have he := matrixList_action s t ψ x [false,true] (by decide)
  simp only [ha,forall_const,ite_true,← funext_iff,matrixList,letter,List.flatMap_cons,
    List.flatMap_nil,List.cons_append,List.nil_append,wordOp_cons,wordOp_nil,mul_one] at he
  rw [unit_action]
  exact he.symm

theorem entry_expansion (A : Op Bool) :
    A = ∑ i : Ind, ∑ j : Ind, entry A i j • (unitOp false i * unitOp true j) := by
  conv_lhs => rw [matrix_expansion A]
  simp_rw [← pairBits.symm.sum_comp]
  simp only [Fintype.sum_prod_type,bits_word]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.sum_comm]
  rfl

variable {X I : Type} [Fintype X]

theorem extend_spot (f : Bool ↪ X) (b : Bool) (i : Ind) :
    extendOp f (unitOp b i) = unitOp (f b) i := by
  simpa [wordOp,relabel] using extend_word f [(b,i)]

theorem expand_gate (f : Bool ↪ X) (A : Op Bool) :
    extendOp f A = ∑ i : Ind, ∑ j : Ind, entry A i j • (unitOp (f false) i * unitOp (f true) j) := by
  conv_lhs => rw [entry_expansion A]
  simp only [extend_sum,extend_smul,extend_mul,extend_spot]

theorem spot_out (f : Bool ↪ X) (A : Op Bool) (x : X) (i : Ind) (hn : ∀ j, f j ≠ x) :
    Commute (unitOp x i) (extendOp f A) := by
  symm
  simpa [wordOp] using extend_commutes f A [(x,i)] (fun j => by simp [sites,hn j])

theorem gate_layer [Nonempty I] [Fintype I] (f : I → Bool ↪ X)
    (hd : ∀ i j, i ≠ j → ∀ a b, f i a ≠ f j b)
    {U : Op Bool} (hu : IsGate U) :
    ∃ V : Op X, IsGate V ∧
      (∀ i b s, act V (unitOp (f i b) s) = extendOp (f i) (act U (unitOp b s))) ∧
      (∀ x, (∀ i a, f i a ≠ x) → ∀ s, act V (unitOp x s) = unitOp x s) := by
  obtain ⟨V,hv,h⟩ := pack_gates (fun i => extendOp (f i) U) (fun i => isGate_extend (f i) hu)
    Finset.univ
  refine ⟨V,hv,fun i b s => ?_,fun x h₀ s => ?_⟩
  · rw [← extend_spot,h i _ fun j hj => ?_,ite_eq_left (Finset.mem_univ _),act_extend]
    rw [act_extend]
    exact ⟨disjoint_commute _ _ _ _ (hd i j hj.symm),disjoint_commute _ _ _ _ (hd i j hj.symm)⟩
  · let i := Classical.arbitrary I
    have hf := (isGate_extend (f i) hu).fixed (spot_out _ _ _ s (h₀ i))
    rw [h i _ fun j _ => ?_,ite_eq_left (Finset.mem_univ _),hf]
    rw [hf]
    exact ⟨spot_out _ _ _ s (h₀ j),spot_out _ _ _ s (h₀ j)⟩

end Strip
end Nematic
