module

public import Nematic.AtlasFork
public import Nematic.FastRows

/-!
# Reconstruction of the fork rows 0 through 150
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace Nematic


namespace Tile.Patches.Fork
set_option maxHeartbeats 0
set_option maxRecDepth 8000

theorem assemble0 : Code.test atlas 8 (frame.build tiles) book 0 2 = true :=
  by decide +kernel
theorem assemble2 : Code.test atlas 8 (frame.build tiles) book 2 2 = true :=
  by decide +kernel
theorem assemble4 : Code.test atlas 8 (frame.build tiles) book 4 2 = true :=
  by decide +kernel
theorem assemble6 : Code.test atlas 8 (frame.build tiles) book 6 2 = true :=
  by decide +kernel
theorem assemble8 : Code.test atlas 8 (frame.build tiles) book 8 2 = true :=
  by decide +kernel
theorem assemble10 : Code.test atlas 8 (frame.build tiles) book 10 2 = true :=
  by decide +kernel
theorem assemble12 : Code.test atlas 8 (frame.build tiles) book 12 2 = true :=
  by decide +kernel
theorem assemble14 : Code.test atlas 8 (frame.build tiles) book 14 2 = true :=
  by decide +kernel
theorem assemble16 : Code.test atlas 8 (frame.build tiles) book 16 2 = true :=
  by decide +kernel
theorem assemble18 : Code.test atlas 8 (frame.build tiles) book 18 2 = true :=
  by decide +kernel
theorem assemble20 : Code.test atlas 8 (frame.build tiles) book 20 2 = true :=
  by decide +kernel
theorem assemble22 : Code.test atlas 8 (frame.build tiles) book 22 2 = true :=
  by decide +kernel
theorem assemble24 : Code.test atlas 8 (frame.build tiles) book 24 2 = true :=
  by decide +kernel
theorem assemble26 : Code.test atlas 8 (frame.build tiles) book 26 2 = true :=
  by decide +kernel
theorem assemble28 : Code.test atlas 8 (frame.build tiles) book 28 2 = true :=
  by decide +kernel
theorem assemble30 : Code.test atlas 8 (frame.build tiles) book 30 2 = true :=
  by decide +kernel
theorem assemble32 : Code.test atlas 8 (frame.build tiles) book 32 2 = true :=
  by decide +kernel
theorem assemble34 : Code.test atlas 8 (frame.build tiles) book 34 2 = true :=
  by decide +kernel
theorem assemble36 : Code.test atlas 8 (frame.build tiles) book 36 2 = true :=
  by decide +kernel
theorem assemble38 : Code.test atlas 8 (frame.build tiles) book 38 2 = true :=
  by decide +kernel
theorem assemble40 : Code.test atlas 8 (frame.build tiles) book 40 2 = true :=
  by decide +kernel
theorem assemble42 : Code.test atlas 8 (frame.build tiles) book 42 2 = true :=
  by decide +kernel
theorem assemble44 : Code.test atlas 8 (frame.build tiles) book 44 2 = true :=
  by decide +kernel
theorem assemble46 : Code.test atlas 8 (frame.build tiles) book 46 2 = true :=
  by decide +kernel
theorem assemble48 : Code.test atlas 8 (frame.build tiles) book 48 2 = true :=
  by decide +kernel
theorem assemble50 : Code.test atlas 8 (frame.build tiles) book 50 2 = true :=
  by decide +kernel
theorem assemble52 : Code.test atlas 8 (frame.build tiles) book 52 2 = true :=
  by decide +kernel
theorem assemble54 : Code.test atlas 8 (frame.build tiles) book 54 2 = true :=
  by decide +kernel
theorem assemble56 : Code.test atlas 8 (frame.build tiles) book 56 2 = true :=
  by decide +kernel
theorem assemble58 : Code.test atlas 8 (frame.build tiles) book 58 2 = true :=
  by decide +kernel
theorem assemble60 : Code.test atlas 8 (frame.build tiles) book 60 2 = true :=
  by decide +kernel
theorem assemble62 : Code.test atlas 8 (frame.build tiles) book 62 2 = true :=
  by decide +kernel
theorem assemble64 : Code.test atlas 8 (frame.build tiles) book 64 2 = true :=
  by decide +kernel
theorem assemble66 : Code.test atlas 8 (frame.build tiles) book 66 2 = true :=
  by decide +kernel
theorem assemble68 : Code.test atlas 8 (frame.build tiles) book 68 2 = true :=
  by decide +kernel
theorem assemble70 : Code.test atlas 8 (frame.build tiles) book 70 2 = true :=
  by decide +kernel
theorem assemble72 : Code.test atlas 8 (frame.build tiles) book 72 2 = true :=
  by decide +kernel
theorem assemble74 : Code.test atlas 8 (frame.build tiles) book 74 2 = true :=
  by decide +kernel
theorem assemble76 : Code.test atlas 8 (frame.build tiles) book 76 2 = true :=
  by decide +kernel
theorem assemble78 : Code.test atlas 8 (frame.build tiles) book 78 2 = true :=
  by decide +kernel
theorem assemble80 : Code.test atlas 8 (frame.build tiles) book 80 2 = true :=
  by decide +kernel
theorem assemble82 : Code.test atlas 8 (frame.build tiles) book 82 2 = true :=
  by decide +kernel
theorem assemble84 : Code.test atlas 8 (frame.build tiles) book 84 2 = true :=
  by decide +kernel
theorem assemble86 : Code.test atlas 8 (frame.build tiles) book 86 2 = true :=
  by decide +kernel
theorem assemble88 : Code.test atlas 8 (frame.build tiles) book 88 2 = true :=
  by decide +kernel
theorem assemble90 : Code.test atlas 8 (frame.build tiles) book 90 2 = true :=
  by decide +kernel
theorem assemble92 : Code.test atlas 8 (frame.build tiles) book 92 2 = true :=
  by decide +kernel
theorem assemble94 : Code.test atlas 8 (frame.build tiles) book 94 2 = true :=
  by decide +kernel
theorem assemble96 : Code.test atlas 8 (frame.build tiles) book 96 2 = true :=
  by decide +kernel
theorem assemble98 : Code.test atlas 8 (frame.build tiles) book 98 2 = true :=
  by decide +kernel
theorem assemble100 : Code.test atlas 8 (frame.build tiles) book 100 2 = true :=
  by decide +kernel
theorem assemble102 : Code.test atlas 8 (frame.build tiles) book 102 2 = true :=
  by decide +kernel
theorem assemble104 : Code.test atlas 8 (frame.build tiles) book 104 2 = true :=
  by decide +kernel
theorem assemble106 : Code.test atlas 8 (frame.build tiles) book 106 2 = true :=
  by decide +kernel
theorem assemble108 : Code.test atlas 8 (frame.build tiles) book 108 2 = true :=
  by decide +kernel
theorem assemble110 : Code.test atlas 8 (frame.build tiles) book 110 2 = true :=
  by decide +kernel
theorem assemble112 : Code.test atlas 8 (frame.build tiles) book 112 2 = true :=
  by decide +kernel
theorem assemble114 : Code.test atlas 8 (frame.build tiles) book 114 2 = true :=
  by decide +kernel
theorem assemble116 : Code.test atlas 8 (frame.build tiles) book 116 2 = true :=
  by decide +kernel
theorem assemble118 : Code.test atlas 8 (frame.build tiles) book 118 2 = true :=
  by decide +kernel
theorem assemble120 : Code.test atlas 8 (frame.build tiles) book 120 2 = true :=
  by decide +kernel
theorem assemble122 : Code.test atlas 8 (frame.build tiles) book 122 2 = true :=
  by decide +kernel
theorem assemble124 : Code.test atlas 8 (frame.build tiles) book 124 2 = true :=
  by decide +kernel
theorem assemble126 : Code.test atlas 8 (frame.build tiles) book 126 2 = true :=
  by decide +kernel
theorem assemble128 : Code.test atlas 8 (frame.build tiles) book 128 2 = true :=
  by decide +kernel
theorem assemble130 : Code.test atlas 8 (frame.build tiles) book 130 2 = true :=
  by decide +kernel
theorem assemble132 : Code.test atlas 8 (frame.build tiles) book 132 2 = true :=
  by decide +kernel
theorem assemble134 : Code.test atlas 8 (frame.build tiles) book 134 2 = true :=
  by decide +kernel
theorem assemble136 : Code.test atlas 8 (frame.build tiles) book 136 2 = true :=
  by decide +kernel
theorem assemble138 : Code.test atlas 8 (frame.build tiles) book 138 2 = true :=
  by decide +kernel
theorem assemble140 : Code.test atlas 8 (frame.build tiles) book 140 2 = true :=
  by decide +kernel
theorem assemble142 : Code.test atlas 8 (frame.build tiles) book 142 2 = true :=
  by decide +kernel
theorem assemble144 : Code.test atlas 8 (frame.build tiles) book 144 2 = true :=
  by decide +kernel
theorem assemble146 : Code.test atlas 8 (frame.build tiles) book 146 2 = true :=
  by decide +kernel
theorem assemble148 : Code.test atlas 8 (frame.build tiles) book 148 2 = true :=
  by decide +kernel
theorem assemble150 : Code.test atlas 8 (frame.build tiles) book 150 1 = true :=
  by decide +kernel

theorem block0 : Code.Part atlas 8 (frame.build tiles) book 0 151 :=
  (Code.parts (Code.parts (Code.parts (Code.parts (Code.parts (Code.parts
    (Code.certify assemble0)
    (Code.certify assemble2)) (Code.parts
    (Code.certify assemble4)
    (Code.certify assemble6))) (Code.parts (Code.parts
    (Code.certify assemble8)
    (Code.certify assemble10)) (Code.parts
    (Code.certify assemble12) (Code.parts
    (Code.certify assemble14)
    (Code.certify assemble16))))) (Code.parts (Code.parts (Code.parts
    (Code.certify assemble18)
    (Code.certify assemble20)) (Code.parts
    (Code.certify assemble22) (Code.parts
    (Code.certify assemble24)
    (Code.certify assemble26)))) (Code.parts (Code.parts
    (Code.certify assemble28)
    (Code.certify assemble30)) (Code.parts
    (Code.certify assemble32) (Code.parts
    (Code.certify assemble34)
    (Code.certify assemble36)))))) (Code.parts (Code.parts (Code.parts (Code.parts
    (Code.certify assemble38)
    (Code.certify assemble40)) (Code.parts
    (Code.certify assemble42)
    (Code.certify assemble44))) (Code.parts (Code.parts
    (Code.certify assemble46)
    (Code.certify assemble48)) (Code.parts
    (Code.certify assemble50) (Code.parts
    (Code.certify assemble52)
    (Code.certify assemble54))))) (Code.parts (Code.parts (Code.parts
    (Code.certify assemble56)
    (Code.certify assemble58)) (Code.parts
    (Code.certify assemble60) (Code.parts
    (Code.certify assemble62)
    (Code.certify assemble64)))) (Code.parts (Code.parts
    (Code.certify assemble66)
    (Code.certify assemble68)) (Code.parts
    (Code.certify assemble70) (Code.parts
    (Code.certify assemble72)
    (Code.certify assemble74))))))) (Code.parts (Code.parts (Code.parts (Code.parts (Code.parts
    (Code.certify assemble76)
    (Code.certify assemble78)) (Code.parts
    (Code.certify assemble80)
    (Code.certify assemble82))) (Code.parts (Code.parts
    (Code.certify assemble84)
    (Code.certify assemble86)) (Code.parts
    (Code.certify assemble88) (Code.parts
    (Code.certify assemble90)
    (Code.certify assemble92))))) (Code.parts (Code.parts (Code.parts
    (Code.certify assemble94)
    (Code.certify assemble96)) (Code.parts
    (Code.certify assemble98) (Code.parts
    (Code.certify assemble100)
    (Code.certify assemble102)))) (Code.parts (Code.parts
    (Code.certify assemble104)
    (Code.certify assemble106)) (Code.parts
    (Code.certify assemble108) (Code.parts
    (Code.certify assemble110)
    (Code.certify assemble112)))))) (Code.parts (Code.parts (Code.parts (Code.parts
    (Code.certify assemble114)
    (Code.certify assemble116)) (Code.parts
    (Code.certify assemble118)
    (Code.certify assemble120))) (Code.parts (Code.parts
    (Code.certify assemble122)
    (Code.certify assemble124)) (Code.parts
    (Code.certify assemble126) (Code.parts
    (Code.certify assemble128)
    (Code.certify assemble130))))) (Code.parts (Code.parts (Code.parts
    (Code.certify assemble132)
    (Code.certify assemble134)) (Code.parts
    (Code.certify assemble136) (Code.parts
    (Code.certify assemble138)
    (Code.certify assemble140)))) (Code.parts (Code.parts
    (Code.certify assemble142)
    (Code.certify assemble144)) (Code.parts
    (Code.certify assemble146) (Code.parts
    (Code.certify assemble148)
    (Code.certify assemble150))))))))

end Tile.Patches.Fork
end Nematic
