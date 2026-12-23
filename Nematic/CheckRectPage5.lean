module

public import Nematic.DataRectPage5
public import Nematic.GramRegions

/-! Integer Gram checks for rect in sector 5. -/

@[expose] public section
namespace Nematic.Gram.Catalog.RectPage5

set_option maxHeartbeats 0
set_option maxRecDepth 8000

theorem mass_ok : weights 29 rectPage5 = true := by decide +kernel

theorem t0 : cornerOK 29 213280800000000 rectPage5 0 29 = true := by decide +kernel

theorem end0 : Corner 29 213280800000000 rectPage5 0 29 :=
  tri t0

theorem positive : ValidRows 29 213280800000000 rectPage5 :=
  ⟨by decide,mass_ok,end0⟩

end Nematic.Gram.Catalog.RectPage5
