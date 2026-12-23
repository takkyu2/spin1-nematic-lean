module

public import Nematic.Transfer

/-!
# Normalized stationary column channels and boundary contraction
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace Nematic


namespace Strip
variable {D X : Type} [Fintype D] [Fintype X]

structure Source (D : Type) [Fintype D] where
  p : D → ℝ
  nonnegative : ∀ a, 0 ≤ p a
  norm : ∑ a, p a = 1
  K : Flow D
  kraus : Kraus K
  trace : ∀ a c, ∑ b, ∑ s, K a s b c s b = if a = c then 1 else 0
  fixed : ∀ b d, ∑ a, p a * ∑ s, K a s b a s d = if b = d then p b else 0

namespace Source
variable (S : Source D)

def start (a b : D) : ℂ := if a = b then S.p a else 0
def startKernel : Pairing D Empty := fun a _ b _ => if a = b then S.p a else 0

theorem start_pos : Positive S.startKernel := by
  refine ⟨D,inferInstance,fun i a _ => if i = a then Real.sqrt (S.p i) else 0,?_⟩
  intro a s b t
  simp [startKernel,ite_mul,mul_ite,← sq,Real.sq_sqrt (S.nonnegative b)]
  split_ifs <;> simp_all

theorem start_read : read S.startKernel [] = S.start := by
  funext a b
  rw [read_empty]
  simp [startKernel,start,Config,apply_ite Complex.ofReal]

theorem start_norm : ∑ a, S.start a a = 1 := by simp [start,← Complex.ofReal_sum,S.norm]

omit [Fintype D] in
theorem empty_flow (K : Flow D) (b d a c : D) :
    flow K [] b d a c = ((∑ s, K a s b c s d:ℝ):ℂ) := by
  simp [flow,Matrix.one_apply]

theorem conserve (B : D → D → ℂ) :
    ∑ b, propagate S.K [] B b b = ∑ a, B a a := by
  unfold propagate
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.sum_comm]
  simp only [empty_flow,← Finset.mul_sum,← Complex.ofReal_sum,S.trace]
  simp [apply_ite Complex.ofReal]

theorem stationary : propagate S.K [] S.start = S.start := by
  funext b d
  simp only [propagate,start,empty_flow,ite_mul,zero_mul,Finset.sum_ite_eq,
    Finset.mem_univ,ite_true,← Complex.ofReal_mul,← Complex.ofReal_sum,S.fixed]
  simp [apply_ite Complex.ofReal]

def single (v : Word C) : ℂ := ∑ b, propagate S.K v S.start b b
def double (w v : Word C) : ℂ := ∑ b, propagate S.K v (propagate S.K w S.start) b b

@[simp] theorem single_nil : S.single [] = 1 := by rw [single,S.stationary,S.start_norm]

theorem double_nil (v : Word C) : S.double [] v = S.single v := by
  rw [double,S.stationary,single]

theorem left (A : Pairing D X) (w : Word X) :
    finish (attach A S.K) (relabel Sum.inl w) = finish A w := by
  rw [show relabel (Sum.inl : X → X ⊕ C) w = pairWord w [] by simp [pairWord],finish,
    read_attach,S.conserve]
  rfl

theorem last (A : Pairing D X) (ha : read A [] = S.start) (v : Word C) :
    read (attach A S.K) (relabel Sum.inr v) = propagate S.K v S.start := by
  rw [show relabel (Sum.inr : C → X ⊕ C) v = pairWord [] v by rfl,read_attach,ha]

theorem follow (A : Pairing D X) (w : Word X) (u v : Word C)
    (hw : read A w = propagate S.K u S.start) :
    finish (attach A S.K) (pairWord w v) = S.double u v := by
  rw [finish,read_attach,hw]
  rfl

end Source
end Strip
end Nematic
