module

public import Nematic.AtlasStar

/-!
# Coverage and stabilizers for Star
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace Nematic


namespace Tile.Patches.Star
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

theorem fixed : ∀ q < frame.count, atlas.fixed frame q (book q) = true := by
  intro q hq
  change q < 4 at hq
  interval_cases q
  · exact fix0
  · exact fix1
  · exact fix2
  · exact fix3

end Tile.Patches.Star
end Nematic
