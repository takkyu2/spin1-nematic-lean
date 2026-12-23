module

public import Nematic.Completed

/-!
# Contracting completed channels at one and two columns
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace Nematic


namespace Strip

variable {D : Type} [Fintype D] {A : Input D}

def scaled (d : ℤ) (H : Column → Column → ℤ) (w : Word C) : ℂ :=
  ∑ s, ∑ t, (H s t : ℂ) / d * wordOp w s t

def Input.L (A : Input D) (w : Word C) (b d : D) : ℂ :=
  scaled (A.M*A.N) (fun s t => A.incoming s t b d) w

def Input.Rt (A : Input D) (w : Word C) (a c : D) : ℂ :=
  scaled A.N (fun s t => A.outgoing s t a c) w

namespace Input.Exact
variable (h : A.Exact)

theorem enter (v : Word C) : propagate A.output v h.source.start = A.L v := by
  funext b d
  simp only [propagate,Source.start,ite_mul,zero_mul,Finset.sum_ite_eq,Finset.mem_univ,ite_true]
  simp only [flow,Finset.mul_sum,L,scaled]
  simp_rw [Finset.sum_comm (s:=(Finset.univ : Finset D)) (t:=(Finset.univ : Finset Column))]
  refine Finset.sum_congr rfl fun s _ => Finset.sum_congr rfl fun t _ => ?_
  simp only [source,← mul_assoc,← Finset.sum_mul,← Complex.ofReal_mul,← Complex.ofReal_sum,h.front]
  simp only [Complex.ofReal_div,Complex.ofReal_mul,Complex.ofReal_intCast,Int.cast_mul]

include h in
theorem leave (v : Word C) (a c : D) : ∑ b, flow A.output v b b a c = A.Rt v a c := by
  simp only [flow,Rt,scaled]
  simp_rw [Finset.sum_comm (s:=(Finset.univ : Finset D)) (t:=(Finset.univ : Finset Column))]
  refine Finset.sum_congr rfl fun s _ => Finset.sum_congr rfl fun t _ => ?_
  simp only [← Finset.sum_mul,← Complex.ofReal_sum,h.back,Complex.ofReal_div,Complex.ofReal_intCast]

theorem oneColumn (v : Word C) : h.source.single v = ∑ b, A.L v b b := by
  rw [Source.single,show h.source.K=A.output from rfl,h.enter]

theorem twoColumns (u v : Word C) :
    h.source.double u v = ∑ a, ∑ c, A.L u a c * A.Rt v a c := by
  rw [Source.double,show h.source.K=A.output from rfl,h.enter]
  unfold propagate
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.sum_comm]
  simp only [← Finset.mul_sum,h.leave]

end Input.Exact

def localOne (H : Column → Column → ℤ) (j : C) (x : Ind) : ℤ :=
  ∑ s, if s j = x.1 then H s (Function.update s j x.2) else 0

def localPair (H : Column → Column → ℤ) (j k : C) (x y : Ind) : ℤ :=
  ∑ s, let t := Function.update s j x.2
       if s j=x.1 ∧ t k=y.1 then H s (Function.update t k y.2) else 0

theorem col_more (j : C) (i : Ind) (w : Word C) (s t : Column) :
    wordOp ((j,i)::w) s t = if s j=i.1 then wordOp w (Function.update s j i.2) t else 0 := by
  rw [word_more]
  congr 1
  congr 4
  exact Subsingleton.elim ..

theorem evalOne (d : ℤ) (H : Column → Column → ℤ) (j : C) (x : Ind) :
    scaled d H [(j,x)] = (localOne H j x:ℂ) / d := by
  simp only [scaled,localOne,Int.cast_sum,Finset.sum_div]
  refine Finset.sum_congr rfl fun s _ => ?_
  simp only [col_more,wordOp_nil,Matrix.one_apply]
  by_cases hx : s j = x.1 <;> simp [hx]

theorem evalPair (d : ℤ) (H : Column → Column → ℤ) (j k : C) (x y : Ind) :
    scaled d H [(j,x),(k,y)] = (localPair H j k x y:ℂ) / d := by
  simp only [scaled,localPair,Int.cast_sum,Finset.sum_div]
  refine Finset.sum_congr rfl fun s _ => ?_
  simp only [col_more,wordOp_nil,Matrix.one_apply]
  by_cases hx : s j = x.1 <;> by_cases hy : Function.update s j x.2 k = y.1 <;> simp [hx,hy]

end Strip
end Nematic
