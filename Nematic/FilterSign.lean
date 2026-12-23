module

public import Nematic.FilterData

/-!
# Coefficient and sign checks of the two autocorrelations
-/

@[expose] public section
noncomputable section
namespace Nematic.Spectral.Example
open Ledger

set_option maxRecDepth 12000
set_option maxHeartbeats 0

theorem lower : Majorize radix major [] [] slack positive := by
  constructor <;> decide +kernel

theorem upper : Majorize radix major window error slack excess := by
  constructor <;> decide +kernel

theorem normalized : W 1 ≤ 1 :=
  filter_le_one (p:=window) hd (by decide +kernel)

theorem group : Grouping radix major foldedRow := by
  constructor <;> decide +kernel

end Nematic.Spectral.Example
