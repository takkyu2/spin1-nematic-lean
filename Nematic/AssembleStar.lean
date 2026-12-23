module

public import Nematic.AtlasStar

/-!
# Reconstruction of the star rows 0 through 45
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace Nematic


namespace Tile.Patches.Star
set_option maxHeartbeats 0
set_option maxRecDepth 8000

theorem assemble0 : Code.validPart atlas 4 (frame.build tiles) book 0 6 = true :=
  by decide +kernel
theorem assemble6 : Code.validPart atlas 4 (frame.build tiles) book 6 6 = true :=
  by decide +kernel
theorem assemble12 : Code.validPart atlas 4 (frame.build tiles) book 12 6 = true :=
  by decide +kernel
theorem assemble18 : Code.validPart atlas 4 (frame.build tiles) book 18 6 = true :=
  by decide +kernel
theorem assemble24 : Code.validPart atlas 4 (frame.build tiles) book 24 6 = true :=
  by decide +kernel
theorem assemble30 : Code.validPart atlas 4 (frame.build tiles) book 30 6 = true :=
  by decide +kernel
theorem assemble36 : Code.validPart atlas 4 (frame.build tiles) book 36 6 = true :=
  by decide +kernel
theorem assemble42 : Code.validPart atlas 4 (frame.build tiles) book 42 4 = true :=
  by decide +kernel

theorem block : Code.Part atlas 4 (frame.build tiles) book 0 46 :=
  (Code.parts (Code.parts (Code.parts
    (Code.portion assemble0)
    (Code.portion assemble6)) (Code.parts
    (Code.portion assemble12)
    (Code.portion assemble18))) (Code.parts (Code.parts
    (Code.portion assemble24)
    (Code.portion assemble30)) (Code.parts
    (Code.portion assemble36)
    (Code.portion assemble42))))

end Tile.Patches.Star
end Nematic
