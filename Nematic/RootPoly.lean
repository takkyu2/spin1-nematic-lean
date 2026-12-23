module

public import Nematic.Detection
public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# A finite binomial envelope for the square-root singularity
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace Nematic


namespace Spectral
open Real

def bin (n : ℕ) : ℝ := (Nat.centralBinom n : ℝ) / 4^n

@[simp] theorem bin_zero : bin 0 = 1 := by simp [bin]

theorem bin_pos (n : ℕ) : 0 < bin n := by
  have := Nat.centralBinom_pos n
  unfold bin
  positivity

theorem bin_step (n : ℕ) : 2 * ((n:ℝ)+1) * bin (n+1) = (2*n+1) * bin n := by
  have he := Nat.succ_mul_centralBinom_succ n
  unfold bin
  rw [pow_succ]
  field_simp
  norm_cast
  rw [mul_assoc 2 (n+1),he]
  ring

theorem bin_decr : Antitone bin := by
  apply antitone_nat_of_succ_le
  intro n
  have hp := bin_pos n
  have := bin_step n
  apply le_of_mul_le_mul_left _ (show (0:ℝ) < 2*(n+1) by positivity)
  linarith

def rootPoly (n : ℕ) (x : ℝ) := ∑ i ∈ Finset.range n, bin i * x^i

theorem rootPoly_step (n : ℕ) (x : ℝ) :
    rootPoly (n+1) x = rootPoly n x + bin n * x^n := Finset.sum_range_succ _ _

@[simp] theorem rootPoly_at_zero (n : ℕ) : rootPoly (n+1) 0 = 1 := by
  induction n with
  | zero => simp [rootPoly]
  | succ n ih => rw [rootPoly_step,ih]; simp

@[fun_prop] theorem rootPoly_cont (n : ℕ) : Continuous (rootPoly n) := by
  unfold rootPoly
  fun_prop

def rootProduct (n : ℕ) (x : ℝ) := rootPoly n x * √(1-x)

theorem rootProduct_diff (n : ℕ) {x : ℝ} (hx : x < 1) :
    HasDerivAt (rootProduct n) (-(n:ℝ) * bin n * x^(n-1) / √(1-x)) x := by
  have hp : 0 < 1-x := sub_pos.mpr hx
  have hs := ((hasDerivAt_id' x).const_sub 1).sqrt hp.ne'
  have hq := sqrt_pos.mpr hp
  induction n with
  | zero => rw [show rootProduct 0 = fun _ => 0 by ext; simp [rootProduct,rootPoly]]
            simpa using hasDerivAt_const x (0:ℝ)
  | succ n ih =>
    have he : rootProduct (n+1) = fun y => rootProduct n y + bin n * y^n * √(1-y) := by
      ext y; rw [rootProduct,rootPoly_step,add_mul]; rfl
    rw [he]
    convert ih.add (((hasDerivAt_pow n x).const_mul (bin n)).mul hs) using 1
    simp only [Nat.add_sub_cancel,Nat.cast_add,Nat.cast_one]
    field_simp
    rw [sq_sqrt hp.le]
    have hv : (n:ℝ) * x^(n-1) * x = n * x^n := by
      cases n with
      | zero => simp
      | succ n => rw [Nat.add_sub_cancel,pow_succ]; ring
    linear_combination -x^n * bin_step n + 2*bin n * hv


theorem rootProduct_negative (N : ℕ) {x : ℝ} (hx : x ≤ 0) :
    1 ≤ rootProduct (2*N+1) x := by
  have ht : AntitoneOn (rootProduct (2*N+1)) (Set.Icc x 0) := by
    refine antitoneOn_of_hasDerivWithinAt_nonpos (f' := fun y =>
      -((2*N+1:ℕ):ℝ) * bin (2*N+1) * y^(2*N+1-1) / √(1-y)) (convex_Icc ..)
      (by unfold rootProduct; fun_prop) (fun y hy => (rootProduct_diff _
        (lt_of_le_of_lt (interior_subset hy).2 zero_lt_one)).hasDerivWithinAt) ?_
    intro y _
    have hp := bin_pos (2*N+1)
    rw [Nat.add_sub_cancel]
    exact div_nonpos_of_nonpos_of_nonneg
      (mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg
        (neg_nonpos.mpr (by positivity)) hp.le) (Even.pow_nonneg (even_two_mul N) _)) (sqrt_nonneg _)
  simpa [rootProduct] using ht (Set.left_mem_Icc.mpr hx) (Set.right_mem_Icc.mpr hx) hx

theorem rootProduct_positive (n : ℕ) (hn : n ≠ 0) {x : ℝ} (ha : 0 ≤ x) (hb : x ≤ 1) :
    1 - x^n ≤ rootProduct n x := by
  let f := fun y => rootProduct n y + y^n
  let d := fun y => (n:ℝ) * y^(n-1) * (1-bin n / √(1-y))
  have hf : Continuous f := by unfold f rootProduct; fun_prop
  have hd (y : ℝ) (hy : y < 1) : HasDerivAt f (d y) y := by
    convert (rootProduct_diff n hy).add (hasDerivAt_pow n y) using 1
    unfold d
    ring
  have he : 1 ≤ f x := by
    rcases le_total (bin n) (√(1-x)) with h|h
    · have ht : MonotoneOn f (Set.Icc 0 x) := by
        refine monotoneOn_of_hasDerivWithinAt_nonneg (f' := d) (convex_Icc ..)
          hf.continuousOn (fun y hy => (hd y (by rw [interior_Icc] at hy; exact hy.2.trans_le hb)).hasDerivWithinAt) ?_
        intro y hy
        rw [interior_Icc] at hy
        have hp : 0 < 1-y := by linarith [hy.2]
        exact mul_nonneg (mul_nonneg (by positivity) (pow_nonneg hy.1.le _))
          (sub_nonneg.mpr ((div_le_one (sqrt_pos.mpr hp)).mpr
            (h.trans (sqrt_le_sqrt (by linarith [hy.2])))))
      have hz : f 0 = 1 := by
        cases n with
        | zero => contradiction
        | succ n => simp [f,rootProduct]
      exact hz.ge.trans (ht (Set.left_mem_Icc.mpr ha) (Set.right_mem_Icc.mpr ha) ha)
    · have ht : AntitoneOn f (Set.Icc x 1) := by
        refine antitoneOn_of_hasDerivWithinAt_nonpos (f' := d) (convex_Icc ..)
          hf.continuousOn (fun y hy => (hd y (by rw [interior_Icc] at hy; exact hy.2)).hasDerivWithinAt) ?_
        intro y hy
        rw [interior_Icc] at hy
        have hp : 0 < 1-y := sub_pos.mpr hy.2
        exact mul_nonpos_of_nonneg_of_nonpos (mul_nonneg (by positivity) (pow_nonneg (ha.trans hy.1.le) _))
          (sub_nonpos.mpr ((one_le_div (sqrt_pos.mpr hp)).mpr
            ((sqrt_le_sqrt (by linarith [hy.1])).trans h)))
      simpa [f,rootProduct] using ht (Set.left_mem_Icc.mpr hb) (Set.right_mem_Icc.mpr hb) hb
  exact sub_le_iff_le_add.mpr he

end Spectral
end Nematic
