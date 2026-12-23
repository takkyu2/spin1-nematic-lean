module

public import Nematic.DataRectPage1
public import Nematic.GramRegions

/-! Integer Gram checks for rect in sector 1. -/

@[expose] public section
namespace Nematic.Gram.Catalog.RectPage1

set_option maxHeartbeats 0
set_option maxRecDepth 8000

theorem mass_ok : weights 29 rectPage1 = true := by decide +kernel

theorem t0 : cornerOK 29 213280800000000 rectPage1 0 29 = true := by decide +kernel

theorem end0 : Corner 29 213280800000000 rectPage1 0 29 :=
  tri t0

theorem positive : ValidRows 29 213280800000000 rectPage1 :=
  ⟨by decide,mass_ok,end0⟩

end Nematic.Gram.Catalog.RectPage1
