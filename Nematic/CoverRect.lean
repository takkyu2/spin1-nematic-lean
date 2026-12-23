module

public import Nematic.AtlasRect

/-!
# Coverage and stabilizers for Rect
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace Nematic


namespace Tile.Patches.Rect
set_option maxHeartbeats 0
set_option maxRecDepth 8000

theorem cover0 : atlas.found frame 0 480 = true := by decide +kernel
theorem cover480 : atlas.found frame 480 249 = true := by decide +kernel

theorem coverage : atlas.Covered frame 0 (3^6) :=
  (Atlas.combine
    (Atlas.span cover0)
    (Atlas.span cover480))

theorem fix0 : atlas.fixed frame 0 (book 0) = true := by decide +kernel
theorem fix1 : atlas.fixed frame 1 (book 1) = true := by decide +kernel
theorem fix2 : atlas.fixed frame 2 (book 2) = true := by decide +kernel
theorem fix3 : atlas.fixed frame 3 (book 3) = true := by decide +kernel
theorem fix4 : atlas.fixed frame 4 (book 4) = true := by decide +kernel
theorem fix5 : atlas.fixed frame 5 (book 5) = true := by decide +kernel
theorem fix6 : atlas.fixed frame 6 (book 6) = true := by decide +kernel
theorem fix7 : atlas.fixed frame 7 (book 7) = true := by decide +kernel

theorem fixed : ∀ q < frame.count, atlas.fixed frame q (book q) = true := by
  intro q hq
  change q < 8 at hq
  interval_cases q
  · exact fix0
  · exact fix1
  · exact fix2
  · exact fix3
  · exact fix4
  · exact fix5
  · exact fix6
  · exact fix7

end Tile.Patches.Rect
end Nematic
