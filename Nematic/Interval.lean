module

public import Nematic.Charges

/-!
# Interpolation at every coupling in the closed interval
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace Nematic


namespace Stencil.Square
open Spectral Ledger

variable {ω : State} {J : ℝ}

def margin (J : ℝ) (ω : State) :=
  weighted ω - (Example.rate0 + (-J*(cBond ω false - dBond ω false))*Example.rateL +
    ((1+J)*(cBond ω false + dBond ω false))*Example.rateH)

set_option maxHeartbeats 1500000 in
theorem interpolate (hm : Minimizes J 1 ω) (ht : 0 ≤ 1+2*J) (hu : 0 ≤ -J)
    (s : ℝ) (he : s = 21/1000-(1+2*J)) :
    margin J ω = mixValue (seen ω) s +
      761/1000 * slack (1+2*J) (cBond ω false) (dBond ω false) +
      117/125*s * slack 0 (cBond ω false) (dBond ω false) := by
  rw [simplify_rows hm ht hu s he,margin,charged hm.1,(c_equal hm.1).1,(c_equal hm.1).2,he]
  simp only [Example.rate0,Example.rateL,Example.rateH,Example.a,Example.b,Example.c,
    Example.costScale,principal,correction,Ledger.value_cons,show ∀ f, value f [] = 0 from
      fun _ => rfl,c0,c1,scale,slack]
  push_cast
  ring

/-- The comparison with the strip at the actual coupling controls the
intercept of the affine energy functional at the same state. -/
theorem intercept {η q d : ℝ} (hη : 0 ≤ η) (hs : 0 ≤ slack η q d) (hd : d ≤ q) :
    -(3/10)*η ≤ slack 0 q d := by
  by_cases h : 0 ≤ slack 0 q d
  · exact le_trans (mul_nonpos_of_nonpos_of_nonneg (by norm_num) hη) h
  have ht : 3*d-1754673210/10000000000 ≤ 3/10 := by
    unfold slack at h
    linarith only [h,hd]
  unfold slack at *
  linarith only [hs,mul_le_mul_of_nonneg_left ht hη]

theorem sufficient (hm : Minimizes J 1 ω) (hs : PointGroup.Symmetric ω)
    (ha : -1/2 ≤ J) (hb : J ≤ -979/2000)
    (hp : -757400/1000000 ≤ value (seen ω) mainRow / (scale:ℝ))
    (hq : -883200/1000000 ≤ value (seen ω) changeRow / (scale:ℝ)) :
    1/250 ≤ bragg ω := by
  have ht : 0 ≤ 1+2*J := by linarith
  have hu : 0 ≤ -J := by linarith
  let s := 21/1000-(1+2*J)
  have h0 : 0 ≤ s := by unfold s; linarith
  have h1 : s ≤ 21/1000 := by unfold s; linarith
  have hs' : 0 ≤ slack (1+2*J) (cBond ω false) (dBond ω false) :=
    sub_nonneg.mpr (Strip.Check.Data.witness ht hm hs)
  have hc : dBond ω false ≤ cBond ω false := by
    have h := (coeff_pos hm ht hu (hs.low J 1) (hs.high J 1)).1
    unfold lowCoeff at h
    by_contra! hn
    exact (not_lt_of_ge h) (mul_neg_of_pos_of_neg (by linarith only [hb]) (sub_neg.mpr hn))
  have hr := mul_le_mul_of_nonneg_left (intercept ht hs' hc)
    (show 0 ≤ 117/125 * s by positivity)
  have hv := mul_nonneg ht
    (show 0 ≤ 85/10000 - 117/125*s * (3/10) by linarith only [h1])
  have hsum : s + (1+2*J) = 21/1000 := by unfold s; ring
  have hh : 1/5000 ≤ margin J ω := by
    rw [interpolate hm ht hu s rfl]
    unfold mixValue c0 c1
    linarith only [hp,mul_le_mul_of_nonneg_left hq h0,h0,hs',hsum,hr,hv]
  apply Example.bragg_lower hm ht hu hs
  intro S hS
  rw [window_eval hm.1 hs hS]
  exact hh

end Stencil.Square
end Nematic
