module

public import Nematic.DataStarPage1
public import Nematic.GramRegions

/-! Integer Gram checks for star in sector 1. -/

@[expose] public section
namespace Nematic.Gram.Catalog.StarPage1

set_option maxHeartbeats 0
set_option maxRecDepth 8000

theorem mass_ok : weights 46 starPage1 = true := by decide +kernel

theorem t0 : cornerOK 46 105327600000000 starPage1 0 46 = true := by decide +kernel

theorem end0 : Corner 46 105327600000000 starPage1 0 46 :=
  tri t0

theorem positive : ValidRows 46 105327600000000 starPage1 :=
  ⟨by decide,mass_ok,end0⟩

end Nematic.Gram.Catalog.StarPage1
