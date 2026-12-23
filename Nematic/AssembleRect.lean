module

public import Nematic.AtlasRect

/-!
# Reconstruction of the rect rows 0 through 28
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace Nematic


namespace Tile.Patches.Rect
set_option maxHeartbeats 0
set_option maxRecDepth 8000

theorem assemble0 : Code.validPart atlas 8 (frame.build tiles) book 0 6 = true :=
  by decide +kernel
theorem assemble6 : Code.validPart atlas 8 (frame.build tiles) book 6 6 = true :=
  by decide +kernel
theorem assemble12 : Code.validPart atlas 8 (frame.build tiles) book 12 6 = true :=
  by decide +kernel
theorem assemble18 : Code.validPart atlas 8 (frame.build tiles) book 18 6 = true :=
  by decide +kernel
theorem assemble24 : Code.validPart atlas 8 (frame.build tiles) book 24 5 = true :=
  by decide +kernel

theorem block : Code.Part atlas 8 (frame.build tiles) book 0 29 :=
  (Code.parts (Code.parts
    (Code.portion assemble0)
    (Code.portion assemble6)) (Code.parts
    (Code.portion assemble12) (Code.parts
    (Code.portion assemble18)
    (Code.portion assemble24))))

end Tile.Patches.Rect
end Nematic
