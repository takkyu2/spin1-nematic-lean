module

public import Nematic.Diagonal
public import Nematic.Channel

/-!
# Exact completion of a rational strip tensor by a positive reset
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace Nematic


namespace Strip

structure Input (D : Type) where
  M : ℤ
  N : ℤ
  p : D → ℤ
  T : D → Column → D → ℤ
  R : D → D → ℤ
  Z : D → D → ℤ
  q : ℤ

variable {D : Type} [Fintype D]

def Admissible (H : D → D → ℤ) : Prop :=
  (∀ a b, H a b = H b a) ∧ (∀ a, ∑ b, |H a b| ≤ 2 * H a a)

theorem Admissible.gram {H : D → D → ℤ} (h : Admissible H) :
    RealGram (fun a b => (H a b:ℝ)) := by
  refine gram_of_diagonal (fun i j => by rw [h.1 i j]) (fun i => ?_)
  exact_mod_cast h.2 i

namespace Input

variable (A : Input D)

def output (a : D) (s : Column) (b c : D) (t : Column) (d : D) : ℝ :=
  ((A.T a s b:ℝ) * A.T c t d +
    if s=0 ∧ t=0 then (A.R a c:ℝ) * A.Z b d / A.q else 0) / A.N

structure Exact (A : Input D) : Prop where
  mass : 0 < A.M
  scale : 0 < A.N
  prob : ∀ a, 0 ≤ A.p a
  norm : ∑ a, A.p a = A.M
  inPSD : Admissible A.R
  outPSD : Admissible A.Z
  reset : 0 < A.q
  traceZ : ∑ b, A.Z b b = A.q
  traceR : ∑ a, A.p a * A.R a a = A.q
  trace : ∀ a c, (∑ b, ∑ s, A.T a s b * A.T c s b) + A.R a c =
    if a=c then A.N else 0
  left : ∀ b d, (∑ a, A.p a * ∑ s, A.T a s b * A.T a s d) + A.Z b d =
    if b=d then A.N * A.p b else 0

variable {A}
namespace Exact
variable (h : A.Exact)
include h

theorem den : 0 < (A.N:ℝ) := by exact_mod_cast h.scale
theorem total : 0 < (A.M:ℝ) := by exact_mod_cast h.mass
theorem spare : 0 < (A.q:ℝ) := by exact_mod_cast h.reset

theorem physical : Kraus A.output := by
  obtain ⟨f,hf⟩ := h.inPSD.gram
  obtain ⟨g,hg⟩ := h.outPSD.gram
  let B := fun (u : Unit ⊕ (D × D)) (a : D) (s : Column) (b : D) =>
    Sum.elim (fun _ => (A.T a s b:ℝ)/Real.sqrt A.N)
      (fun p : D × D => if s=0 then f a p.1 * g b p.2 / Real.sqrt (A.q*A.N:ℝ) else 0) u
  refine ⟨_,inferInstance,B,fun a s b c t d => ?_⟩
  rw [output,Fintype.sum_sum_type,Fintype.sum_prod_type]
  simp only [B,Sum.elim_inl,Sum.elim_inr,Fintype.sum_unique]
  rw [div_mul_div_comm,← sq,Real.sq_sqrt h.den.le]
  by_cases hs : s=0
  · by_cases ht : t=0
    · simp only [hs,ht,ite_true,true_and]
      have hp := h.spare
      have hn := h.den
      simp only [div_mul_div_comm,← sq,Real.sq_sqrt (mul_pos hp hn).le,
        mul_mul_mul_comm (f a _) (g b _) (f c _) (g d _),← Finset.sum_div,
        ← Finset.mul_sum,← Finset.sum_mul,← hf,← hg]
      field_simp
    · simp [ht]
  · simp [hs]

end Exact
end Input
end Strip
end Nematic
