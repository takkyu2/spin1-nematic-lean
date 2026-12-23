module

public import Nematic.AtlasSquare

/-!
# Coverage and stabilizers for Square
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace Nematic


namespace Tile.Patches.Square
set_option maxHeartbeats 0
set_option maxRecDepth 8000

theorem cover0 : atlas.found frame 0 480 = true := by decide +kernel
theorem cover480 : atlas.found frame 480 480 = true := by decide +kernel
theorem cover960 : atlas.found frame 960 480 = true := by decide +kernel
theorem cover1440 : atlas.found frame 1440 480 = true := by decide +kernel
theorem cover1920 : atlas.found frame 1920 480 = true := by decide +kernel
theorem cover2400 : atlas.found frame 2400 480 = true := by decide +kernel
theorem cover2880 : atlas.found frame 2880 480 = true := by decide +kernel
theorem cover3360 : atlas.found frame 3360 480 = true := by decide +kernel
theorem cover3840 : atlas.found frame 3840 480 = true := by decide +kernel
theorem cover4320 : atlas.found frame 4320 480 = true := by decide +kernel
theorem cover4800 : atlas.found frame 4800 480 = true := by decide +kernel
theorem cover5280 : atlas.found frame 5280 480 = true := by decide +kernel
theorem cover5760 : atlas.found frame 5760 480 = true := by decide +kernel
theorem cover6240 : atlas.found frame 6240 480 = true := by decide +kernel
theorem cover6720 : atlas.found frame 6720 480 = true := by decide +kernel
theorem cover7200 : atlas.found frame 7200 480 = true := by decide +kernel
theorem cover7680 : atlas.found frame 7680 480 = true := by decide +kernel
theorem cover8160 : atlas.found frame 8160 480 = true := by decide +kernel
theorem cover8640 : atlas.found frame 8640 480 = true := by decide +kernel
theorem cover9120 : atlas.found frame 9120 480 = true := by decide +kernel
theorem cover9600 : atlas.found frame 9600 480 = true := by decide +kernel
theorem cover10080 : atlas.found frame 10080 480 = true := by decide +kernel
theorem cover10560 : atlas.found frame 10560 480 = true := by decide +kernel
theorem cover11040 : atlas.found frame 11040 480 = true := by decide +kernel
theorem cover11520 : atlas.found frame 11520 480 = true := by decide +kernel
theorem cover12000 : atlas.found frame 12000 480 = true := by decide +kernel
theorem cover12480 : atlas.found frame 12480 480 = true := by decide +kernel
theorem cover12960 : atlas.found frame 12960 480 = true := by decide +kernel
theorem cover13440 : atlas.found frame 13440 480 = true := by decide +kernel
theorem cover13920 : atlas.found frame 13920 480 = true := by decide +kernel
theorem cover14400 : atlas.found frame 14400 480 = true := by decide +kernel
theorem cover14880 : atlas.found frame 14880 480 = true := by decide +kernel
theorem cover15360 : atlas.found frame 15360 480 = true := by decide +kernel
theorem cover15840 : atlas.found frame 15840 480 = true := by decide +kernel
theorem cover16320 : atlas.found frame 16320 480 = true := by decide +kernel
theorem cover16800 : atlas.found frame 16800 480 = true := by decide +kernel
theorem cover17280 : atlas.found frame 17280 480 = true := by decide +kernel
theorem cover17760 : atlas.found frame 17760 480 = true := by decide +kernel
theorem cover18240 : atlas.found frame 18240 480 = true := by decide +kernel
theorem cover18720 : atlas.found frame 18720 480 = true := by decide +kernel
theorem cover19200 : atlas.found frame 19200 480 = true := by decide +kernel
theorem cover19680 : atlas.found frame 19680 3 = true := by decide +kernel

theorem coverage : atlas.Covered frame 0 (3^9) :=
  (Atlas.combine (Atlas.combine (Atlas.combine (Atlas.combine (Atlas.combine
    (Atlas.span cover0)
    (Atlas.span cover480)) (Atlas.combine
    (Atlas.span cover960) (Atlas.combine
    (Atlas.span cover1440)
    (Atlas.span cover1920)))) (Atlas.combine (Atlas.combine
    (Atlas.span cover2400)
    (Atlas.span cover2880)) (Atlas.combine
    (Atlas.span cover3360) (Atlas.combine
    (Atlas.span cover3840)
    (Atlas.span cover4320))))) (Atlas.combine (Atlas.combine (Atlas.combine
    (Atlas.span cover4800)
    (Atlas.span cover5280)) (Atlas.combine
    (Atlas.span cover5760) (Atlas.combine
    (Atlas.span cover6240)
    (Atlas.span cover6720)))) (Atlas.combine (Atlas.combine
    (Atlas.span cover7200) (Atlas.combine
    (Atlas.span cover7680)
    (Atlas.span cover8160))) (Atlas.combine
    (Atlas.span cover8640) (Atlas.combine
    (Atlas.span cover9120)
    (Atlas.span cover9600)))))) (Atlas.combine (Atlas.combine (Atlas.combine (Atlas.combine
    (Atlas.span cover10080)
    (Atlas.span cover10560)) (Atlas.combine
    (Atlas.span cover11040) (Atlas.combine
    (Atlas.span cover11520)
    (Atlas.span cover12000)))) (Atlas.combine (Atlas.combine
    (Atlas.span cover12480)
    (Atlas.span cover12960)) (Atlas.combine
    (Atlas.span cover13440) (Atlas.combine
    (Atlas.span cover13920)
    (Atlas.span cover14400))))) (Atlas.combine (Atlas.combine (Atlas.combine
    (Atlas.span cover14880)
    (Atlas.span cover15360)) (Atlas.combine
    (Atlas.span cover15840) (Atlas.combine
    (Atlas.span cover16320)
    (Atlas.span cover16800)))) (Atlas.combine (Atlas.combine
    (Atlas.span cover17280) (Atlas.combine
    (Atlas.span cover17760)
    (Atlas.span cover18240))) (Atlas.combine
    (Atlas.span cover18720) (Atlas.combine
    (Atlas.span cover19200)
    (Atlas.span cover19680)))))))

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

end Tile.Patches.Square
end Nematic
