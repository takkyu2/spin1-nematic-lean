module

public import Nematic.FilterSums
public import Nematic.FilterCap

/-!
# An explicit infrared estimate for the square lattice
-/

@[expose] public section
noncomputable section
namespace Nematic.Spectral.Example
open Ledger

set_option maxRecDepth 12000
set_option maxHeartbeats 0

def a : ℤ := 510272600
def b : ℤ := 284435000
def c : ℤ := 4655827000
def costScale : ℤ := 10000000000
def rate0 := (a:ℝ)/costScale
def rateL := (b:ℝ)/costScale
def rateH := (c:ℝ)/costScale

theorem budget : Budget R 192 ((cap:ℝ)/scale) rate0 rateL rateH := by
  apply price hd (show 0 < costScale by decide +kernel) (show 0 ≤ cap by decide +kernel) cap_range
  · change paid 192 scale costScale a (m0 384 major) _
    rw [m0,cost0,cost1]
    unfold paid
    decide +kernel
  · change paid 192 scale costScale b (mL 384 major) _
    rw [mL,cost0,cost1,cost2,cost3,cost4]
    unfold paid
    decide +kernel
  · change paid 192 scale costScale c (mH 384 major) _
    rw [mH,cost0,cost1,cost2,cost3,cost4]
    unfold paid
    decide +kernel

theorem bragg_lower {J : ℝ} {ω : State} (h : Minimizes J 1 ω)
    (hη : 0 ≤ 1+2*J) (hj : 0 ≤ -J) (hs : PointGroup.Symmetric ω)
    (hW : ∀ S, Spectrum (qCorr ω 0) S → 1/5000 ≤ S W -
      (rate0 + (-J*(cBond ω false - dBond ω false))*rateL +
      ((1+J)*(cBond ω false + dBond ω false))*rateH)) : 1/250 ≤ bragg ω := by
  rw [show (1:ℝ)/250 = 20*(1/5000) by norm_num]
  exact budget.intensity h hη hj (hs.low J 1) (hs.high J 1) (Trig.scale (scale:ℝ)⁻¹ (series_trig window))
    normalized (upper.filter_bound hd) hW

end Nematic.Spectral.Example
