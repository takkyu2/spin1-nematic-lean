module

public import Nematic.Receipts
public import Nematic.GateEval

/-!
# The explicit affine energy estimate
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace Nematic


namespace Strip.Check.Data

def tSum : ℤ := 1880949465707679758703792868142505155977812851986164221163618777159363388575121878502920267674532861911034170104668777286026641141537704949446909464673437775758436713578923721270101096731787295173950730672610496
def pSum : ℤ := 2600511964113994164704641871604524588752400665967452562537630859180637791175692076721827199248087388688607189394953178484973107591819476921767124470750935625679363025003238586615266638693994870415089612837024704

set_option maxHeartbeats 0
set_option maxRecDepth 8000

theorem unitary : G.Sound := by
  apply checkGate
  all_goals decide +kernel

theorem t_correct : subtotal G A.base (sheet A P) true = tSum := by decide +kernel
theorem p_correct : subtotal G A.base (sheet A P) false = pSum := by decide +kernel

theorem fees : TrialCheck G A.base A.sheet 10000000000 7594835284 1754673210 := by
  rw [receipt]
  apply checkSums _ _ _ tSum pSum _ _ _ t_correct p_correct <;> decide +kernel

theorem witness {J : ℝ} (hj : 0 ≤ 1+2*J) {ω : State} (hm : Minimizes J 1 ω)
    (hs : PointGroup.Symmetric ω) :
    7594835284/10000000000 + (1+2*J)*(1754673210/10000000000) ≤
    5*cBond ω false + 3*(1+2*J)*dBond ω false := by
  have h := variational_lower exactA unitary (by decide) fees hj hm hs
  push_cast at h
  exact h

end Strip.Check.Data
end Nematic
