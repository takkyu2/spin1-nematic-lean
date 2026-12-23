module

public import Nematic.Plane

/-!
# The thermodynamic infrared inequality tested off or at zero momentum
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace Nematic


namespace Spectral

variable {ω : State} {J : ℝ} {M : Functional}

theorem Increasing.continuous (h : Increasing M) : Continuous M := by
  let T : Symbol →L[ℝ] ℝ := M.mkContinuous (M 1) (fun f => by
    rw [Real.norm_eq_abs,mul_comm]
    exact h.bound f)
  exact T.continuous

def infiniteDispersion (u w : Bool → ℝ) : Symbol :=
  ∑ a, ((2 * (u a + w a)) • (1:Symbol) + (2 * (w a - u a)) • cs (step a))

theorem dispersion_limit (u w : Bool → ℝ) :
    Tendsto (fun L => dispersion L u w) atTop (𝓝 (infiniteDispersion u w)) := by
  unfold dispersion infiniteDispersion
  apply tendsto_finsetSum
  intro a _
  have he := (tendsto_const_nhds (x := (2*(u a + w a)) • (1:Symbol))).add
    (((overlap_limit (step a)).const_mul (2*(w a-u a))).smul
      (tendsto_const_nhds (x := cs (step a))))
  simpa only [mul_one] using he

def squareRoot (f : Symbol) : Symbol :=
  (⟨Real.sqrt,Real.continuous_sqrt⟩ : ContinuousMap ℝ ℝ).comp f

theorem squareRoot_continuous : Continuous squareRoot :=
  ContinuousMap.continuous_postcomp _

def majorant (J : ℝ) (ω : State) : Symbol :=
  squareRoot ((3/4:ℝ) • (infiniteDispersion (fun _ => 1) (fun _ => 0) *
    infiniteDispersion (lowCoeff J 1 ω) (highCoeff J 1 ω)))

def finiteCap (J : ℝ) (ω : State) (L : ℕ) : Symbol :=
  squareRoot ((3/4:ℝ) • (dispersion L (fun _ => 1) (fun _ => 0) *
    dispersion L (lowCoeff J 1 ω) (highCoeff J 1 ω)))

theorem finiteCap_limit (J : ℝ) (ω : State) :
    Tendsto (finiteCap J ω) atTop (𝓝 (majorant J ω)) :=
  (squareRoot_continuous.tendsto _).comp
    (tendsto_const_nhds.smul ((dispersion_limit _ _).mul (dispersion_limit _ _)))

theorem finiteCap_bound (h : Minimizes J 1 ω) (ht : 0 ≤ 1+2*J) (hu : 0 ≤ -J)
    (L : ℕ) (k : Zone) : fejer L (stiffness ω) k ≤ finiteCap J ω L k := by
  let d := dispersion L (fun _ => 1) (fun _ => 0) k
  let c := dispersion L (lowCoeff J 1 ω) (highCoeff J 1 ω) k
  let b := fejer L (stiffness ω) k
  have hp (t : ℝ) : 0 ≤ d * (t*t) + (-4*b) * t + 3*c := by
    dsimp [d,c,b]
    linarith only [plane_bound h ht hu L k t]
  have hd := discrim_le_zero hp
  unfold discrim at hd
  change b ≤ Real.sqrt (3/4 * (d*c))
  exact Real.le_sqrt_of_sq_le (by linarith only [hd])

structure Spectrum (c : Cell → ℝ) (S : Functional) : Prop where
  inc : Increasing S
  coeff : ∀ x, S (cs x) = c x

theorem static_spectrum (h : TI ω) : ∃ S, Spectrum (qCorr ω 0) S := by
  obtain ⟨S,hS⟩ := fejer_cluster h.positive
  exact ⟨S,hS.inc,hS.coeff (qCorr_even h)⟩

theorem infrared (h : Minimizes J 1 ω) (ht : 0 ≤ 1+2*J) (hu : 0 ≤ -J) :
    ∃ M, Spectrum (stiffness ω) M ∧
      ∀ f : Symbol, (∀ k, 0 ≤ f k) → M f ≤ uniform (majorant J ω * f) := by
  obtain ⟨M,hM⟩ := fejer_cluster h.1.positive.lap
  refine ⟨M,⟨hM.inc,hM.coeff (stiff_even h.1)⟩,fun f hf => ?_⟩
  have hh := (uniform_inc.continuous.tendsto _).comp
    ((finiteCap_limit J ω).mul (tendsto_const_nhds (x := f)))
  refine le_of_tendsto_of_tendsto (hM.conv f) (hh.mono_left along_le)
    (Eventually.of_forall fun L => ?_)
  exact uniform_inc _ _ fun k => mul_le_mul_of_nonneg_right (finiteCap_bound h ht hu L k) (hf k)

end Spectral
end Nematic
