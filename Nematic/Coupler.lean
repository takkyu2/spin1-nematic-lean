module

public import Nematic.Sheet

/-!
# Integer two-site gates and their one- and two-site pullbacks
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace Nematic


namespace Strip
open Matrix

structure Coupler where
  g : ℤ
  u : C → C → C → C → ℤ

namespace Coupler
variable (G : Coupler)

def op : Op Bool := Matrix.of fun s t =>
  (G.u (s false) (s true) (t false) (t true):ℂ) / G.g

def Sound : Prop := 0 < G.g ∧ ∀ i j k l : C,
  ∑ a, ∑ b, G.u a b i j * G.u a b k l = if i=k ∧ j=l then G.g^2 else 0

def pair (s t : Ind) : IntPair := fun x y =>
  G.u s.1 t.1 x.1 y.1 * G.u s.2 t.2 x.2 y.2

def half (a : Bool) (s : Ind) : IntPair := fun x y =>
  ∑ i, if a then G.pair (i,i) s x y else G.pair s (i,i) x y

def sq := G.g*G.g

theorem op_bits (a b c d : C) :
    G.op (bits a b) (bits c d) = (G.u a b c d:ℂ)/G.g := rfl

theorem orthogonal (h : G.Sound) : IsGate G.op := by
  have hg : (G.g : ℂ) ≠ 0 := by exact_mod_cast h.1.ne'
  apply Matrix.ext
  intro s t
  rw [Matrix.mul_apply,← pairBits.symm.sum_comp,Fintype.sum_prod_type]
  simp only [conjTranspose_apply,op,of_apply,pairBits,Equiv.symm_mk,Equiv.coe_fn_mk,bits,
    Bool.false_eq_true,ite_false,ite_true,Complex.star_def,map_div₀,map_intCast,div_mul_div_comm,
    ← Finset.sum_div,← Int.cast_mul,← Int.cast_sum,h.2,Matrix.one_apply]
  have he : (s false = t false ∧ s true = t true) ↔ s=t := by
    constructor
    · intro hf
      ext a; cases a <;> tauto
    · rintro rfl; simp
  simp only [he]
  split <;> simp [hg,pow_two]

theorem pull_entry (s t x y : Ind) :
    both G.op s t x y = (G.pair s t x y:ℂ)/G.sq := by
  have hh : unitOp false s * unitOp true t = wordOp (matrixWord (bits s.1 t.1) (bits s.2 t.2)) :=
    (bits_word (bits s.1 t.1) (bits s.2 t.2)).symm
  rw [both,entry,hh,act,Matrix.mul_assoc,Matrix.mul_apply]
  simp only [Matrix.mul_apply,unit_entry,ite_and,ite_mul,zero_mul,
    Matrix.conjTranspose_apply,Complex.star_def,one_mul,pair,sq,Int.cast_mul]
  simp [mul_ite,op_bits,div_mul_div_comm]

theorem pull_half (a : Bool) (s x y : Ind) :
    endpoint G.op a s x y = (G.half a s x y:ℂ)/G.sq := by
  cases a
  · have he : unitOp false s = ∑ i, unitOp false s * unitOp true (i,i) := by
      rw [← Finset.mul_sum,units_sum,mul_one]
    rw [endpoint,he,act_sum]
    change (∑ i, act G.op (unitOp false s * unitOp true (i,i))) _ _ = _
    simp only [Matrix.sum_apply,← show ∀ t, both G.op s t x y =
      act G.op (unitOp false s * unitOp true t) (bits x.1 y.1) (bits x.2 y.2) from fun _ => rfl,
      pull_entry,half,Bool.false_eq_true,ite_false,Int.cast_sum,Finset.sum_div]
  · have he : unitOp true s = ∑ i, unitOp false (i,i) * unitOp true s := by
      rw [← Finset.sum_mul,units_sum,one_mul]
    rw [endpoint,he,act_sum]
    change (∑ i, act G.op (unitOp false (i,i) * unitOp true s)) _ _ = _
    simp only [Matrix.sum_apply,← show ∀ t, both G.op t s x y =
      act G.op (unitOp false t * unitOp true s) (bits x.1 y.1) (bits x.2 y.2) from fun _ => rfl,
      pull_entry,half,ite_true,Int.cast_sum,Finset.sum_div]

end Coupler
end Strip
end Nematic
