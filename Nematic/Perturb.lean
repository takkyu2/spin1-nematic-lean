module

public import Nematic.Source
public import Mathlib.Tactic.Module

/-!
# Exact extraction of the quadratic coefficient
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace Nematic


namespace Weak
open Matrix
variable {X : Type} [Fintype X]

def weight (F : Op X) (t : ℝ) := (denom ((t:ℂ) • F))⁻¹
def main (F : Op X) (t : ℝ) := F * weight F t
def shift (F : Op X) (t : ℝ) := (Fᴴ * F) * weight F t

theorem denom_eq (F : Op X) (t : ℝ) :
    denom ((t:ℂ) • F) = 1 + ((t:ℂ)^2) • (Fᴴ * F) := by
  simp only [denom,conjTranspose_smul,Complex.star_def,Complex.conj_ofReal,
    Matrix.smul_mul,Matrix.mul_smul,smul_smul,sq]

theorem left_eq (F : Op X) (t : ℝ) :
    left ((t:ℂ) • F) = 1 - (2*(t:ℂ)^2) • shift F t := by
  let Q := (t:ℂ) • F
  have he := Matrix.mul_nonsing_inv _ (regular Q)
  change left Q = _
  conv_rhs => lhs; rw [← he]
  simp only [Q,left,shift,weight,denom,conjTranspose_smul,Complex.star_def,Complex.conj_ofReal,
    Matrix.smul_mul,Matrix.mul_smul,smul_smul,Matrix.add_mul,Matrix.sub_mul,Matrix.one_mul]
  module

theorem right_eq (F : Op X) (t : ℝ) :
    right ((t:ℂ) • F) = (2*(t:ℂ)) • main F t := by
  unfold right main weight
  rw [Matrix.add_mul,Matrix.smul_mul,← add_smul,two_mul]

def delta (F H : Op X) (t : ℝ) :=
  act (main F t) H - (1/2 : ℂ) • ((shift F t)ᴴ * H + H * shift F t) +
    (t:ℂ)^2 • act (shift F t) H

theorem delta_eq (F H : Op X) (t : ℝ) :
    act (left ((t:ℂ) • F)) H + act (right ((t:ℂ) • F)) H - H =
      ((4*t^2 : ℝ) : ℂ) • delta F H t := by
  rw [left_eq,right_eq,delta]
  push_cast
  simp only [act,conjTranspose_sub,conjTranspose_one,conjTranspose_smul,Complex.star_def,
    map_mul,map_ofNat,map_pow,Complex.conj_ofReal,Matrix.sub_mul,Matrix.mul_sub,
    Matrix.smul_mul,Matrix.mul_smul,Matrix.mul_one,Matrix.one_mul]
  module

theorem diff_eq (F H : Op X) (t : ℝ) :
    cross (left ((t:ℂ) • F)) (right ((t:ℂ) • F)) H =
      ((2*t : ℝ) : ℂ) • cross (left ((t:ℂ) • F)) (main F t) H := by
  rw [right_eq,cross,cross]
  push_cast
  simp only [conjTranspose_smul,Complex.star_def,map_mul,map_ofNat,Complex.conj_ofReal,
    Matrix.smul_mul,Matrix.mul_smul,smul_add]

@[simp] theorem weight_zero (F : Op X) : weight F 0 = 1 := by simp [weight,denom]

theorem weight_cont (F : Op X) : Continuous (weight F) := by
  have hu : Continuous fun t : ℝ => denom ((t:ℂ) • F) := by
    simp_rw [denom_eq]
    fun_prop
  exact continuous_iff_continuousAt.mpr fun t =>
    (inv_continuous ((t:ℂ) • F)).tendsto.comp (hu.tendsto t)

theorem delta_cont (F H : Op X) : Continuous (delta F H) := by
  have hc := weight_cont F
  unfold delta act main shift
  fun_prop

end Weak
end Nematic
