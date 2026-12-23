module

public import Nematic.Static
public import Mathlib.Analysis.SpecialFunctions.Complex.CircleAddChar
public import Mathlib.Topology.ContinuousMap.Compact

/-!
# Dual torus and its real harmonics
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace Nematic


namespace Spectral
open Complex

abbrev Zone := Circle × Circle
abbrev Symbol := ContinuousMap Zone ℝ

def plane (k : Zone) (x : Cell) : Circle := k.1^x.1 * k.2^x.2

def cs (x : Cell) : Symbol := ⟨fun k => (plane k x : ℂ).re, by
  unfold plane
  fun_prop⟩
def sn (x : Cell) : Symbol := ⟨fun k => (plane k x : ℂ).im, by
  unfold plane
  fun_prop⟩

def gamma : Symbol := (1/2:ℝ) • (cs (step false) + cs (step true))

@[simp] theorem gamma_eval (k : Zone) : gamma k = (cs (step false) k + cs (step true) k)/2 := by
  change (1/2:ℝ) * (cs (step false) k + cs (step true) k) = _
  ring

@[simp] theorem plane_zero (k : Zone) : plane k 0 = 1 := by simp [plane]

theorem plane_add (k : Zone) (x y : Cell) : plane k (x+y) = plane k x * plane k y := by
  simp only [plane,Prod.fst_add,Prod.snd_add,zpow_add]
  ac_rfl

theorem plane_neg (k : Zone) (x : Cell) : (plane k (-x) : ℂ) = conj (plane k x : ℂ) := by
  have he : plane k (-x) = (plane k x)⁻¹ := by simp [plane,mul_comm]
  rw [he]
  exact Circle.coe_inv_eq_conj _

@[simp] theorem cs_zero : cs 0 = 1 := by ext k; simp [cs]
@[simp] theorem cs_neg (x : Cell) : cs (-x) = cs x := by ext k; simp [cs,plane_neg]

theorem cs_add (x y : Cell) (k : Zone) :
    cs (x+y) k = cs x k * cs y k - sn x k * sn y k := by
  simp [cs,sn,plane_add,mul_re]

theorem cs_sub (x y : Cell) (k : Zone) :
    cs (x-y) k = cs x k * cs y k + sn x k * sn y k := by
  simp [sub_eq_add_neg,cs,sn,plane_add,plane_neg,mul_re]

theorem cs_mul (x y : Cell) : cs x * cs y = (1/2:ℝ) • (cs (x+y) + cs (x-y)) := by
  ext k
  change cs x k * cs y k = (1/2:ℝ) * (cs (x+y) k + cs (x-y) k)
  rw [cs_add,cs_sub]
  ring

theorem pythagoras (x : Cell) (k : Zone) : cs x k ^ 2 + sn x k ^ 2 = 1 := by
  simpa [sq] using (cs_sub x x k).symm

theorem cs_bound (x : Cell) (k : Zone) : |cs x k| ≤ 1 := by
  exact (abs_re_le_norm (plane k x : ℂ)).trans_eq (Circle.norm_coe _)

theorem g_bound (k : Zone) : |gamma k| ≤ 1 := by
  rw [gamma_eval,abs_div,abs_of_pos (by norm_num : (0:ℝ)<2)]
  linarith [abs_add_le (cs (step false) k) (cs (step true) k),
    cs_bound (step false) k,cs_bound (step true) k]

end Spectral
end Nematic
