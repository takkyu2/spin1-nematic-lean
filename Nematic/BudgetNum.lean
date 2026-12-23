module

public import Nematic.IntegerWalk

/-!
# Clearing all denominators in the three moment bounds
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace Nematic


namespace Spectral
open Ledger

def m0 (n : ℕ) (s : Row) : ℤ := 672 * sumNum n 0 s + 112 * sumNum n 1 s
def mL (n : ℕ) (s : Row) : ℤ := 15 * (286 * sumNum n 0 s - 334 * sumNum n 1 s
  + 56 * sumNum n 2 s - 9 * sumNum n 3 s + sumNum n 4 s)
def mH (n : ℕ) (s : Row) : ℤ := 15 * (286 * sumNum n 0 s + 238 * sumNum n 1 s
  - 40 * sumNum n 2 s + 7 * sumNum n 3 s - sumNum n 4 s)

theorem offset_expansion (X : Symbol) : (3920:ℝ) • (X * offset) =
    (672:ℝ) • (X * gamma^0) + (112:ℝ) • (X * gamma^1) := by
  ext k
  simp only [ContinuousMap.add_apply,ContinuousMap.smul_apply,ContinuousMap.pow_apply,
    ContinuousMap.mul_apply,smul_eq_mul,offset_eval]
  ring

theorem falling_expansion (X : Symbol) : (3920:ℝ) • (X * falling) =
    (15:ℝ) • ((286:ℝ) • (X * gamma^0) - (334:ℝ) • (X * gamma^1)
    + (56:ℝ) • (X * gamma^2) - (9:ℝ) • (X * gamma^3) + (X * gamma^4)) := by
  ext k
  simp only [falling,ContinuousMap.add_apply,ContinuousMap.sub_apply,ContinuousMap.one_apply,
    ContinuousMap.smul_apply,ContinuousMap.pow_apply,ContinuousMap.mul_apply,smul_eq_mul,slope_eval]
  ring

theorem rising_expansion (X : Symbol) : (3920:ℝ) • (X * rising) =
    (15:ℝ) • ((286:ℝ) • (X * gamma^0) + (238:ℝ) • (X * gamma^1)
    - (40:ℝ) • (X * gamma^2) + (7:ℝ) • (X * gamma^3) - (X * gamma^4)) := by
  ext k
  simp only [rising,ContinuousMap.add_apply,ContinuousMap.sub_apply,ContinuousMap.one_apply,
    ContinuousMap.smul_apply,ContinuousMap.pow_apply,ContinuousMap.mul_apply,smul_eq_mul,slope_eval]
  ring

theorem eval_offset (n : ℕ) (s : Row) :
    3920*uniform (binPoly n * series s * offset)*momentDen n = m0 n s := by
  rw [← smul_eq_mul (3920:ℝ),← map_smul,offset_expansion,m0]
  simp only [map_add,map_smul,smul_eq_mul]
  push_cast
  rw [← sumNum_eq n 0 (by decide),← sumNum_eq n 1 (by decide)]
  ring

theorem eval_falling (n : ℕ) (s : Row) :
    3920*uniform (binPoly n * series s * falling)*momentDen n = mL n s := by
  rw [← smul_eq_mul (3920:ℝ),← map_smul,falling_expansion,mL]
  simp only [map_add,map_smul,map_sub,smul_eq_mul]
  push_cast
  rw [← sumNum_eq n 0 (by decide),← sumNum_eq n 1 (by decide),
    ← sumNum_eq n 2 (by decide),← sumNum_eq n 3 (by decide),← sumNum_eq n 4 (by decide)]
  ring

theorem eval_rising (n : ℕ) (s : Row) :
    3920*uniform (binPoly n * series s * rising)*momentDen n = mH n s := by
  rw [← smul_eq_mul (3920:ℝ),← map_smul,rising_expansion,mH]
  simp only [map_add,map_smul,map_sub,smul_eq_mul]
  push_cast
  rw [← sumNum_eq n 0 (by decide),← sumNum_eq n 1 (by decide),
    ← sumNum_eq n 2 (by decide),← sumNum_eq n 3 (by decide),← sumNum_eq n 4 (by decide)]
  ring

def lastNum (i : ℕ) : ℤ := ((256 * cb (2*i) * cb i ^ 2 : ℕ):ℤ)

theorem lastNum_eq (i : ℕ) : evenMass i * momentDen (2*i) = lastNum i := by
  unfold evenMass bin momentDen lastNum
  rw [cb_eq,cb_eq]
  push_cast
  rw [show (16:ℝ)=4^2 by norm_num,← pow_mul,show 2*(2*i)=2*i+2*i by omega,pow_add,pow_mul (4:ℝ)]
  field_simp
  ring_nf
  rw [mul_comm i 2,pow_mul (4:ℝ)]
  norm_num

theorem momentDen_pos (n : ℕ) : (0:ℝ) < momentDen n := by unfold momentDen; positivity

end Spectral
end Nematic
