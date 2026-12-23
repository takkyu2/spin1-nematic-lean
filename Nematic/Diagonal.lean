module

public import Nematic.CompletionC

/-!
# From symmetric diagonal dominance to a real Gram representation
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace Nematic


open Matrix
open scoped MatrixOrder

variable {I : Type} [Fintype I]

theorem row_estimate (E : I → I → ℝ) (x : I → ℝ) (hs : ∀ i j, E i j = E j i) :
    0 ≤ (∑ i, (∑ j, |E i j|) * (x i)^2) + ∑ i, ∑ j, x i * (E i j * x j) := by
  have he (i j : I) : 0 ≤ |E i j| * (x i)^2 + |E j i| * (x j)^2 +
      2 * (x i * (E i j * x j)) := by
    rw [hs j i]
    rcases le_total 0 (E i j) with h|h
    · rw [abs_of_nonneg h]
      linarith only [mul_nonneg h (sq_nonneg (x i+x j))]
    · rw [abs_of_nonpos h]
      linarith only [mul_nonpos_of_nonpos_of_nonneg h (sq_nonneg (x i-x j))]
  have h := Finset.sum_nonneg (s:=Finset.univ) fun i _ =>
    Finset.sum_nonneg (s:=Finset.univ) fun j _ => he i j
  simp only [Finset.sum_add_distrib,← Finset.mul_sum] at h
  rw [Finset.sum_comm (f:=fun i j => |E j i| * (x j)^2)] at h
  simp only [Finset.sum_mul,← Finset.mul_sum]
  linarith only [h]

def RealGram (G : I → I → ℝ) : Prop :=
  ∃ v : I → I → ℝ, ∀ i j, G i j = ∑ a, v i a * v j a

theorem gram_of_diagonal {G : I → I → ℝ} (hs : ∀ i j, G i j = G j i)
    (hd : ∀ i, ∑ j, |G i j| ≤ 2 * G i i) : RealGram G := by
  let A := Matrix.of G
  have hh : A.IsHermitian := by
    ext i j
    simp only [A,conjTranspose_apply,of_apply,star_trivial,hs j i]
  have hp : A.PosSemidef := by
    refine PosSemidef.of_dotProduct_mulVec_nonneg hh (fun x => ?_)
    let E := fun i j => if i=j then (0:ℝ) else G i j
    have he (i j : I) : E i j = E j i := by simp [E,eq_comm,hs i j]
    have hl (i) : ∑ j, |E i j| ≤ G i i := by
      have ha (j) : |G i j| = |E i j| + (if i=j then |G i i| else 0) := by
        by_cases hi : i=j <;> simp [E,hi]
      have hb := hd i
      rw [Finset.sum_congr rfl (fun j _ => ha j)] at hb
      rw [Finset.sum_add_distrib] at hb
      simp only [Finset.sum_ite_eq,Finset.mem_univ,ite_true] at hb
      linarith only [hb,le_abs_self (G i i)]
    have hx (i) : ∑ j, x i * (G i j * x j) =
        G i i * x i ^ 2 + ∑ j, x i * (E i j * x j) := by
      have hy (j) : x i * (G i j * x j) =
          (if i=j then G i i * x i ^ 2 else 0) + x i * (E i j * x j) := by
        by_cases hi : i=j
        · simp [E,hi]; ring
        · simp [E,hi]
      simp_rw [hy]
      simp [Finset.sum_add_distrib]
    simp only [dotProduct,mulVec,Pi.star_apply,star_trivial,Finset.mul_sum,A,of_apply,hx,
      Finset.sum_add_distrib]
    exact (row_estimate E x he).trans (add_le_add_left
      (Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_right (hl i) (sq_nonneg _)) _)
  let V := CFC.sqrt A
  have hv : Vᴴ = V := (nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg A)).isHermitian
  have hq : V * Vᴴ = A := by rw [hv]; exact CFC.sqrt_mul_sqrt_self _ hp.nonneg
  refine ⟨V,fun i j => ?_⟩
  simpa only [A,Matrix.mul_apply,of_apply,conjTranspose_apply,star_trivial] using
    congrArg (fun H : Matrix I I ℝ => H i j) hq.symm

end Nematic
