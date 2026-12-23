module

public import Nematic.StripData

/-!
# Verification of the stationary tensor and its marginal tables
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace Nematic


namespace Strip.Check.Data
set_option maxHeartbeats 0
set_option maxRecDepth 12000

theorem exactA : A.Exact := by
  apply input A
  all_goals decide +kernel

theorem middleA : middle A P = true := by decide +kernel

theorem enter0 (x : Ind) : enter A P 0 x = true := by
  rcases x with ⟨a,b⟩
  fin_cases a <;> fin_cases b <;> decide +kernel

theorem enter1 (x : Ind) : enter A P 1 x = true := by
  rcases x with ⟨a,b⟩
  fin_cases a <;> fin_cases b <;> decide +kernel

theorem enter2 (x : Ind) : enter A P 2 x = true := by
  rcases x with ⟨a,b⟩
  fin_cases a <;> fin_cases b <;> decide +kernel

theorem leave0 (x : Ind) : leave A P 0 x = true := by
  rcases x with ⟨a,b⟩
  fin_cases a <;> fin_cases b <;> decide +kernel

theorem leave1 (x : Ind) : leave A P 1 x = true := by
  rcases x with ⟨a,b⟩
  fin_cases a <;> fin_cases b <;> decide +kernel

theorem leave2 (x : Ind) : leave A P 2 x = true := by
  rcases x with ⟨a,b⟩
  fin_cases a <;> fin_cases b <;> decide +kernel

theorem receipt : A.sheet = sheet A P := by
  apply sheet_spec A P exactA middleA
  · intro j x
    fin_cases j
    · exact enter0 x
    · exact enter1 x
    · exact enter2 x
  · intro j x
    fin_cases j
    · exact leave0 x
    · exact leave1 x
    · exact leave2 x
  · intro j
    fin_cases j <;> decide +kernel

end Strip.Check.Data
end Nematic
