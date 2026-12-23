module

public import Nematic.DataStarPage2
public import Nematic.GramRegions

/-! Integer Gram checks for star in sector 2. -/

@[expose] public section
namespace Nematic.Gram.Catalog.StarPage2

set_option maxHeartbeats 0
set_option maxRecDepth 8000

theorem mass_ok : weights 46 starPage2 = true := by decide +kernel

theorem t0 : cornerOK 46 105327600000000 starPage2 0 46 = true := by decide +kernel

theorem end0 : Corner 46 105327600000000 starPage2 0 46 :=
  tri t0

theorem positive : ValidRows 46 105327600000000 starPage2 :=
  ⟨by decide,mass_ok,end0⟩

end Nematic.Gram.Catalog.StarPage2
