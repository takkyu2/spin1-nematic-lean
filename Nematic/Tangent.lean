module

public import Nematic.Remainder

/-!
# An affine upper bound in the two independent bond responses
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace Nematic


namespace Spectral
variable {J u w : ℝ} {ω : State}

theorem dispersion_flat {a b : Bool → ℝ} (ha : ∀ i, a i = u) (hb : ∀ i, b i = w)
    (k : Zone) : infiniteDispersion a b k = 4 * (u * (1-gamma k) + w * (1+gamma k)) := by
  simp only [infiniteDispersion,Fintype.sum_bool,ContinuousMap.add_apply,ContinuousMap.smul_apply,
    ContinuousMap.one_apply,smul_eq_mul,ha,hb,gamma_eval]
  ring

theorem coeff_pos (h : Minimizes J 1 ω) (ht : 0 ≤ 1+2*J) (hu : 0 ≤ -J)
    (ha : ∀ i, lowCoeff J 1 ω i = u) (hb : ∀ i, highCoeff J 1 ω i = w) :
    0 ≤ u ∧ 0 ≤ w := by
  have he (k : Zone) : 0 ≤ 4 * (u * (1-gamma k) + w * (1+gamma k)) := by
    rw [← dispersion_flat ha hb]
    have hf : Continuous (fun f : Symbol => f k) := by fun_prop
    exact ge_of_tendsto' ((hf.tendsto _).comp (dispersion_limit _ _)) fun L => by
      dsimp only [Function.comp_apply]
      linarith only [plane_bound h ht hu L k 0]
  have hn : gamma (-1,-1) = -1 := by norm_num [gamma_eval,cs,plane,step]
  have hp : gamma 1 = 1 := by norm_num
  constructor
  · specialize he (-1,-1)
    rw [hn] at he
    linarith
  · specialize he 1
    rw [hp] at he
    linarith

def offset : Symbol := (1/5:ℝ) • ((1:Symbol) - (1/7:ℝ) • (1-gamma))
def slope : Symbol := (15/16:ℝ) • ((1:Symbol) + (1/7:ℝ) • (1-gamma)
  + (1/49:ℝ) • (1-gamma)^2 + (1/245:ℝ) • (1-gamma)^3)
def falling : Symbol := slope * (1-gamma)
def rising : Symbol := slope * (1+gamma)
def tangent (u w : ℝ) : Symbol := offset + u • falling + w • rising

theorem offset_eval (k : Zone) : offset k = 1/5 * (1-1/7*(1-gamma k)) := rfl
theorem slope_eval (k : Zone) : slope k = 15/16 * (1+1/7*(1-gamma k) +
    1/49*(1-gamma k)^2+1/245*(1-gamma k)^3) := rfl

theorem tangent_eval (u w : ℝ) (k : Zone) : tangent u w k =
    offset k + slope k * (u * (1-gamma k) + w * (1+gamma k)) := by
  simp only [tangent,falling,rising,ContinuousMap.add_apply,ContinuousMap.smul_apply,
    smul_eq_mul,ContinuousMap.mul_apply,ContinuousMap.one_apply,ContinuousMap.sub_apply]
  ring

theorem offset_bds (k : Zone) : offset k ∈ Set.Icc (0:ℝ) (1/5) := by
  rw [offset_eval]
  have := abs_le.mp (g_bound k)
  constructor <;> linarith

theorem slope_bds (k : Zone) : slope k ∈ Set.Icc (0:ℝ) (21/16) := by
  rw [slope_eval]
  have h := abs_le.mp (g_bound k)
  have h₁ : 0 ≤ 1-gamma k := by linarith
  have h₂ : 1-gamma k ≤ 2 := by linarith
  exact ⟨by positivity, by linarith only [h₂,pow_le_pow_left₀ h₁ h₂ 2,pow_le_pow_left₀ h₁ h₂ 3]⟩

theorem rising_bd (k : Zone) : rising k ≤ 15/8 := by
  change slope k * (1+gamma k) ≤ _
  rw [slope_eval]
  have h := abs_le.mp (g_bound k)
  have h₁ : 0 ≤ 1-gamma k := by linarith
  have ht : 0 ≤ (1-gamma k)*(175 + 25*(1-gamma k) + 3*(1-gamma k)^2 + (1-gamma k)^3) :=
    by positivity
  linear_combination 3/784 * ht

theorem tangent_prod (k : Zone) : 3/4 ≤ 4 * offset k * slope k := by
  rw [offset_eval,slope_eval]
  have h₁ : 0 ≤ 1-gamma k := sub_nonneg.mpr (abs_le.mp (g_bound k)).2
  have h₂ : 0 ≤ 1+gamma k := by linarith [(abs_le.mp (g_bound k)).1]
  linear_combination 3/6860 * mul_nonneg (pow_nonneg h₁ 3) h₂

theorem tangent_pos (hu : 0 ≤ u) (hw : 0 ≤ w) (k : Zone) : 0 ≤ tangent u w k := by
  rw [tangent_eval]
  have h₁ : 0 ≤ 1-gamma k := sub_nonneg.mpr (abs_le.mp (g_bound k)).2
  have h₂ : 0 ≤ 1+gamma k := by linarith [(abs_le.mp (g_bound k)).1]
  have h₃ := (slope_bds k).1
  have h₄ := (offset_bds k).1
  positivity

theorem tangent_majorizes (ha : ∀ i, lowCoeff J 1 ω i = u) (hb : ∀ i, highCoeff J 1 ω i = w)
    (hu : 0 ≤ u) (hw : 0 ≤ w) (k : Zone) :
    majorant J ω k ≤ 4 * √(1-gamma k) * tangent u w k := by
  have h₁ : 0 ≤ 1-gamma k := sub_nonneg.mpr (abs_le.mp (g_bound k)).2
  have h₂ : 0 ≤ 1+gamma k := by linarith [(abs_le.mp (g_bound k)).1]
  let m := u*(1-gamma k)+w*(1+gamma k)
  have hm : 0 ≤ m := by unfold m; positivity
  have ht : 3/4*m ≤ (tangent u w k)^2 := by
    rw [tangent_eval]
    change 3/4*m ≤ (offset k + slope k*m)^2
    nlinarith only [mul_le_mul_of_nonneg_right (tangent_prod k) hm,
      sq_nonneg (offset k-slope k*m)]
  have hp := tangent_pos hu hw k
  change Real.sqrt (3/4*(infiniteDispersion _ _ k * infiniteDispersion _ _ k)) ≤ _
  rw [dispersion_flat ha hb,dispersion_flat (u:=1) (w:=0) (fun _ => rfl) (fun _ => rfl)]
  apply (Real.sqrt_le_iff).mpr
  refine ⟨by positivity,?_⟩
  rw [mul_pow,mul_pow,Real.sq_sqrt h₁]
  unfold m at ht
  linarith only [mul_le_mul_of_nonneg_left ht h₁]

end Spectral
end Nematic
