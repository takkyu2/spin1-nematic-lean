module

public import Nematic.RootPoly

/-!
# Odd truncations dominate the regularized kernel on the whole Brillouin zone
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace Nematic


namespace Spectral
open Real

def binPoly (n : ℕ) : Symbol := ∑ i ∈ Finset.range n, bin i • gamma^i

theorem binPoly_eval (n : ℕ) (k : Zone) :
    binPoly n k = rootPoly n (gamma k) := by
  simp only [binPoly,rootPoly,ContinuousMap.sum_apply,ContinuousMap.smul_apply,smul_eq_mul,
    ContinuousMap.pow_apply]

theorem binPoly_step (n : ℕ) : binPoly (n+1) = binPoly n + bin n • gamma^n :=
  Finset.sum_range_succ _ _

theorem binPoly_origin (n : ℕ) : 0 ≤ rootPoly n 1 := by
  exact Finset.sum_nonneg fun i _ => mul_nonneg (bin_pos i).le (by simp)

theorem binPoly_bound {n N : ℕ} (hn : n ≤ 2*N+1) (k : Zone) :
    4 * highPass n k * √(1-gamma k) ≤ binPoly (2*N+1) k := by
  have hg := (abs_le.mp (g_bound k)).2
  rw [binPoly_eval]
  rcases hg.eq_or_lt with h|h
  · rw [h,sub_self,sqrt_zero,mul_zero]
    exact binPoly_origin _
  have ht : 4 * ((1-gamma k) * highPass n k) = 1 - smooth k ^ n :=
    DFunLike.congr_fun (highPass_identity n) k
  apply le_of_mul_le_mul_right _ (sqrt_pos.mpr (sub_pos.mpr h))
  rw [mul_assoc (4 * _),← sq,sq_sqrt (sub_nonneg.mpr h.le),show
    4 * highPass n k * (1-gamma k) = 4 * ((1-gamma k)*highPass n k) by ring,ht]
  change 1 - smooth k ^ n ≤ rootProduct (2*N+1) (gamma k)
  rcases le_total (gamma k) 0 with hl|hl
  · exact (sub_le_self _ (pow_nonneg (smooth_range k).1 n)).trans (rootProduct_negative N hl)
  · have hs : gamma k ≤ smooth k := by change gamma k ≤ (1/2:ℝ) * (1+gamma k); linarith
    exact le_trans (sub_le_sub_left ((pow_le_pow_left₀ hl hs (2*N+1)).trans
      (pow_le_pow_of_le_one (smooth_range k).1 (smooth_range k).2 hn)) _)
        (rootProduct_positive _ (by omega) hl h.le)

def binPair (i : ℕ) : Symbol := bin (2*i) • gamma^(2*i) + bin (2*i+1) • gamma^(2*i+1)

theorem binPair_nn (i : ℕ) (k : Zone) : 0 ≤ binPair i k := by
  simp only [binPair,ContinuousMap.add_apply,ContinuousMap.smul_apply,smul_eq_mul,
    ContinuousMap.pow_apply]
  rw [pow_succ]
  have h : 0 ≤ bin (2*i)+bin (2*i+1)*gamma k := by
    nlinarith only [bin_decr (Nat.le_succ (2*i)),
      mul_le_mul_of_nonneg_left (abs_le.mp (g_bound k)).1 (bin_pos (2*i+1)).le]
  convert mul_nonneg (Even.pow_nonneg (even_two_mul i) (gamma k)) h using 1
  ring

end Spectral
end Nematic
