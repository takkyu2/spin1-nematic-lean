module

public import Nematic.Reset

/-!
# The reset contributes only the two integral slack matrices at the endpoints
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace Nematic


namespace Strip.Input
variable {D : Type} [Fintype D] (A : Input D)

def incoming (s t : Column) (b d : D) : ℤ :=
  (∑ a, A.p a * (A.T a s b * A.T a t d)) + if s=0 ∧ t=0 then A.Z b d else 0

def outgoing (s t : Column) (a c : D) : ℤ :=
  (∑ b, A.T a s b * A.T c t b) + if s=0 ∧ t=0 then A.R a c else 0

variable {A}
namespace Exact
variable (h : A.Exact)
include h

theorem front (s t : Column) (b d : D) :
    ∑ a, ((A.p a:ℝ) / A.M) * A.output a s b a t d =
      (A.incoming s t b d : ℝ)/(A.M*A.N:ℝ) := by
  have he : (∑ a, (A.p a:ℝ) * A.R a a) = A.q := by exact_mod_cast h.traceR
  have hh : ∑ a, (A.p a:ℝ) * ((A.R a a:ℝ) * A.Z b d / A.q) = A.Z b d := by
    simp_rw [← mul_div_assoc,← mul_assoc,← Finset.sum_div,← Finset.sum_mul,he]
    field_simp [h.spare.ne']
  simp only [output,incoming,div_mul_div_comm,mul_add,← Finset.sum_div,Finset.sum_add_distrib,
    Int.cast_add,Int.cast_sum,Int.cast_mul,apply_ite ((↑) : ℤ → ℝ),Int.cast_zero]
  by_cases H : s=0 ∧ t=0 <;> simp only [H,true_and,ite_true,ite_false,hh,mul_zero,Finset.sum_const_zero]

theorem back (s t : Column) (a c : D) :
    ∑ b, A.output a s b c t b = (A.outgoing s t a c:ℝ)/A.N := by
  have he : (∑ b, (A.Z b b:ℝ)) = A.q := by exact_mod_cast h.traceZ
  have hh : (∑ b, (A.R a c:ℝ)*A.Z b b/A.q) = A.R a c := by
    rw [← Finset.sum_div,← Finset.mul_sum,he]
    exact mul_div_cancel_right₀ _ h.spare.ne'
  simp only [output,outgoing,← Finset.sum_div,Finset.sum_add_distrib,Int.cast_add,
    Int.cast_sum,Int.cast_mul,apply_ite ((↑) : ℤ → ℝ),Int.cast_zero]
  by_cases H : s=0 ∧ t=0 <;> simp only [H,true_and,ite_true,ite_false,hh,Finset.sum_const_zero]

theorem preserve (a c : D) :
    ∑ b, ∑ s, A.output a s b c s b = if a=c then 1 else 0 := by
  have ht : ∑ s, A.outgoing s s a c = if a=c then A.N else 0 := by
    simp only [outgoing,and_self,Finset.sum_add_distrib,Finset.sum_ite_eq',
      Finset.mem_univ,ite_true]
    rw [Finset.sum_comm,h.trace]
  rw [Finset.sum_comm]
  simp_rw [h.back]
  rw [← Finset.sum_div,← Int.cast_sum,ht]
  split <;> simp [h.den.ne']

theorem stable (b d : D) :
    ∑ a, ((A.p a:ℝ)/A.M) * ∑ s, A.output a s b a s d =
      if b=d then (A.p b:ℝ)/A.M else 0 := by
  have ht : ∑ s, A.incoming s s b d = if b=d then A.N * A.p b else 0 := by
    simp only [incoming,and_self,Finset.sum_add_distrib,Finset.sum_ite_eq',
      Finset.mem_univ,ite_true]
    rw [Finset.sum_comm]
    simp only [← Finset.mul_sum,h.left]
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm]
  simp_rw [h.front]
  rw [← Finset.sum_div,← Int.cast_sum,ht]
  split
  · rw [Int.cast_mul]; field_simp [h.den.ne',h.total.ne']
  · simp

def source (h : A.Exact) : Source D where
  p a := (A.p a:ℝ) / A.M
  nonnegative a := div_nonneg (by exact_mod_cast h.prob a) h.total.le
  norm := by rw [← Finset.sum_div,← Int.cast_sum,h.norm,div_self h.total.ne']
  K := A.output
  kraus := h.physical
  trace := h.preserve
  fixed := h.stable

end Exact
end Strip.Input
end Nematic
