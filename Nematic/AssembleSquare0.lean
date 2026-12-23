module

public import Nematic.AtlasSquare
public import Nematic.FastRows

/-!
# Reconstruction of the square rows 0 through 107
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace Nematic


namespace Tile.Patches.Square
set_option maxHeartbeats 0
set_option maxRecDepth 8000

theorem assemble0 : Code.test atlas 8 (frame.build tiles) book 0 1 = true :=
  by decide +kernel
theorem assemble1 : Code.test atlas 8 (frame.build tiles) book 1 1 = true :=
  by decide +kernel
theorem assemble2 : Code.test atlas 8 (frame.build tiles) book 2 1 = true :=
  by decide +kernel
theorem assemble3 : Code.test atlas 8 (frame.build tiles) book 3 1 = true :=
  by decide +kernel
theorem assemble4 : Code.test atlas 8 (frame.build tiles) book 4 1 = true :=
  by decide +kernel
theorem assemble5 : Code.test atlas 8 (frame.build tiles) book 5 1 = true :=
  by decide +kernel
theorem assemble6 : Code.test atlas 8 (frame.build tiles) book 6 1 = true :=
  by decide +kernel
theorem assemble7 : Code.test atlas 8 (frame.build tiles) book 7 1 = true :=
  by decide +kernel
theorem assemble8 : Code.test atlas 8 (frame.build tiles) book 8 1 = true :=
  by decide +kernel
theorem assemble9 : Code.test atlas 8 (frame.build tiles) book 9 1 = true :=
  by decide +kernel
theorem assemble10 : Code.test atlas 8 (frame.build tiles) book 10 1 = true :=
  by decide +kernel
theorem assemble11 : Code.test atlas 8 (frame.build tiles) book 11 1 = true :=
  by decide +kernel
theorem assemble12 : Code.test atlas 8 (frame.build tiles) book 12 1 = true :=
  by decide +kernel
theorem assemble13 : Code.test atlas 8 (frame.build tiles) book 13 1 = true :=
  by decide +kernel
theorem assemble14 : Code.test atlas 8 (frame.build tiles) book 14 1 = true :=
  by decide +kernel
theorem assemble15 : Code.test atlas 8 (frame.build tiles) book 15 1 = true :=
  by decide +kernel
theorem assemble16 : Code.test atlas 8 (frame.build tiles) book 16 1 = true :=
  by decide +kernel
theorem assemble17 : Code.test atlas 8 (frame.build tiles) book 17 1 = true :=
  by decide +kernel
theorem assemble18 : Code.test atlas 8 (frame.build tiles) book 18 1 = true :=
  by decide +kernel
theorem assemble19 : Code.test atlas 8 (frame.build tiles) book 19 1 = true :=
  by decide +kernel
theorem assemble20 : Code.test atlas 8 (frame.build tiles) book 20 1 = true :=
  by decide +kernel
theorem assemble21 : Code.test atlas 8 (frame.build tiles) book 21 1 = true :=
  by decide +kernel
theorem assemble22 : Code.test atlas 8 (frame.build tiles) book 22 1 = true :=
  by decide +kernel
theorem assemble23 : Code.test atlas 8 (frame.build tiles) book 23 1 = true :=
  by decide +kernel
theorem assemble24 : Code.test atlas 8 (frame.build tiles) book 24 1 = true :=
  by decide +kernel
theorem assemble25 : Code.test atlas 8 (frame.build tiles) book 25 1 = true :=
  by decide +kernel
theorem assemble26 : Code.test atlas 8 (frame.build tiles) book 26 1 = true :=
  by decide +kernel
theorem assemble27 : Code.test atlas 8 (frame.build tiles) book 27 1 = true :=
  by decide +kernel
theorem assemble28 : Code.test atlas 8 (frame.build tiles) book 28 1 = true :=
  by decide +kernel
theorem assemble29 : Code.test atlas 8 (frame.build tiles) book 29 1 = true :=
  by decide +kernel
theorem assemble30 : Code.test atlas 8 (frame.build tiles) book 30 1 = true :=
  by decide +kernel
theorem assemble31 : Code.test atlas 8 (frame.build tiles) book 31 1 = true :=
  by decide +kernel
theorem assemble32 : Code.test atlas 8 (frame.build tiles) book 32 1 = true :=
  by decide +kernel
theorem assemble33 : Code.test atlas 8 (frame.build tiles) book 33 1 = true :=
  by decide +kernel
theorem assemble34 : Code.test atlas 8 (frame.build tiles) book 34 1 = true :=
  by decide +kernel
theorem assemble35 : Code.test atlas 8 (frame.build tiles) book 35 1 = true :=
  by decide +kernel
theorem assemble36 : Code.test atlas 8 (frame.build tiles) book 36 1 = true :=
  by decide +kernel
theorem assemble37 : Code.test atlas 8 (frame.build tiles) book 37 1 = true :=
  by decide +kernel
theorem assemble38 : Code.test atlas 8 (frame.build tiles) book 38 1 = true :=
  by decide +kernel
theorem assemble39 : Code.test atlas 8 (frame.build tiles) book 39 1 = true :=
  by decide +kernel
theorem assemble40 : Code.test atlas 8 (frame.build tiles) book 40 1 = true :=
  by decide +kernel
theorem assemble41 : Code.test atlas 8 (frame.build tiles) book 41 1 = true :=
  by decide +kernel
theorem assemble42 : Code.test atlas 8 (frame.build tiles) book 42 1 = true :=
  by decide +kernel
theorem assemble43 : Code.test atlas 8 (frame.build tiles) book 43 1 = true :=
  by decide +kernel
theorem assemble44 : Code.test atlas 8 (frame.build tiles) book 44 1 = true :=
  by decide +kernel
theorem assemble45 : Code.test atlas 8 (frame.build tiles) book 45 1 = true :=
  by decide +kernel
theorem assemble46 : Code.test atlas 8 (frame.build tiles) book 46 1 = true :=
  by decide +kernel
theorem assemble47 : Code.test atlas 8 (frame.build tiles) book 47 1 = true :=
  by decide +kernel
theorem assemble48 : Code.test atlas 8 (frame.build tiles) book 48 1 = true :=
  by decide +kernel
theorem assemble49 : Code.test atlas 8 (frame.build tiles) book 49 1 = true :=
  by decide +kernel
theorem assemble50 : Code.test atlas 8 (frame.build tiles) book 50 1 = true :=
  by decide +kernel
theorem assemble51 : Code.test atlas 8 (frame.build tiles) book 51 1 = true :=
  by decide +kernel
theorem assemble52 : Code.test atlas 8 (frame.build tiles) book 52 1 = true :=
  by decide +kernel
theorem assemble53 : Code.test atlas 8 (frame.build tiles) book 53 1 = true :=
  by decide +kernel
theorem assemble54 : Code.test atlas 8 (frame.build tiles) book 54 1 = true :=
  by decide +kernel
theorem assemble55 : Code.test atlas 8 (frame.build tiles) book 55 1 = true :=
  by decide +kernel
theorem assemble56 : Code.test atlas 8 (frame.build tiles) book 56 1 = true :=
  by decide +kernel
theorem assemble57 : Code.test atlas 8 (frame.build tiles) book 57 1 = true :=
  by decide +kernel
theorem assemble58 : Code.test atlas 8 (frame.build tiles) book 58 1 = true :=
  by decide +kernel
theorem assemble59 : Code.test atlas 8 (frame.build tiles) book 59 1 = true :=
  by decide +kernel
theorem assemble60 : Code.test atlas 8 (frame.build tiles) book 60 1 = true :=
  by decide +kernel
theorem assemble61 : Code.test atlas 8 (frame.build tiles) book 61 1 = true :=
  by decide +kernel
theorem assemble62 : Code.test atlas 8 (frame.build tiles) book 62 1 = true :=
  by decide +kernel
theorem assemble63 : Code.test atlas 8 (frame.build tiles) book 63 1 = true :=
  by decide +kernel
theorem assemble64 : Code.test atlas 8 (frame.build tiles) book 64 1 = true :=
  by decide +kernel
theorem assemble65 : Code.test atlas 8 (frame.build tiles) book 65 1 = true :=
  by decide +kernel
theorem assemble66 : Code.test atlas 8 (frame.build tiles) book 66 1 = true :=
  by decide +kernel
theorem assemble67 : Code.test atlas 8 (frame.build tiles) book 67 1 = true :=
  by decide +kernel
theorem assemble68 : Code.test atlas 8 (frame.build tiles) book 68 1 = true :=
  by decide +kernel
theorem assemble69 : Code.test atlas 8 (frame.build tiles) book 69 1 = true :=
  by decide +kernel
theorem assemble70 : Code.test atlas 8 (frame.build tiles) book 70 1 = true :=
  by decide +kernel
theorem assemble71 : Code.test atlas 8 (frame.build tiles) book 71 1 = true :=
  by decide +kernel
theorem assemble72 : Code.test atlas 8 (frame.build tiles) book 72 1 = true :=
  by decide +kernel
theorem assemble73 : Code.test atlas 8 (frame.build tiles) book 73 1 = true :=
  by decide +kernel
theorem assemble74 : Code.test atlas 8 (frame.build tiles) book 74 1 = true :=
  by decide +kernel
theorem assemble75 : Code.test atlas 8 (frame.build tiles) book 75 1 = true :=
  by decide +kernel
theorem assemble76 : Code.test atlas 8 (frame.build tiles) book 76 1 = true :=
  by decide +kernel
theorem assemble77 : Code.test atlas 8 (frame.build tiles) book 77 1 = true :=
  by decide +kernel
theorem assemble78 : Code.test atlas 8 (frame.build tiles) book 78 1 = true :=
  by decide +kernel
theorem assemble79 : Code.test atlas 8 (frame.build tiles) book 79 1 = true :=
  by decide +kernel
theorem assemble80 : Code.test atlas 8 (frame.build tiles) book 80 1 = true :=
  by decide +kernel
theorem assemble81 : Code.test atlas 8 (frame.build tiles) book 81 1 = true :=
  by decide +kernel
theorem assemble82 : Code.test atlas 8 (frame.build tiles) book 82 1 = true :=
  by decide +kernel
theorem assemble83 : Code.test atlas 8 (frame.build tiles) book 83 1 = true :=
  by decide +kernel
theorem assemble84 : Code.test atlas 8 (frame.build tiles) book 84 1 = true :=
  by decide +kernel
theorem assemble85 : Code.test atlas 8 (frame.build tiles) book 85 1 = true :=
  by decide +kernel
theorem assemble86 : Code.test atlas 8 (frame.build tiles) book 86 1 = true :=
  by decide +kernel
theorem assemble87 : Code.test atlas 8 (frame.build tiles) book 87 1 = true :=
  by decide +kernel
theorem assemble88 : Code.test atlas 8 (frame.build tiles) book 88 1 = true :=
  by decide +kernel
theorem assemble89 : Code.test atlas 8 (frame.build tiles) book 89 1 = true :=
  by decide +kernel
theorem assemble90 : Code.test atlas 8 (frame.build tiles) book 90 1 = true :=
  by decide +kernel
theorem assemble91 : Code.test atlas 8 (frame.build tiles) book 91 1 = true :=
  by decide +kernel
theorem assemble92 : Code.test atlas 8 (frame.build tiles) book 92 1 = true :=
  by decide +kernel
theorem assemble93 : Code.test atlas 8 (frame.build tiles) book 93 1 = true :=
  by decide +kernel
theorem assemble94 : Code.test atlas 8 (frame.build tiles) book 94 1 = true :=
  by decide +kernel
theorem assemble95 : Code.test atlas 8 (frame.build tiles) book 95 1 = true :=
  by decide +kernel
theorem assemble96 : Code.test atlas 8 (frame.build tiles) book 96 1 = true :=
  by decide +kernel
theorem assemble97 : Code.test atlas 8 (frame.build tiles) book 97 1 = true :=
  by decide +kernel
theorem assemble98 : Code.test atlas 8 (frame.build tiles) book 98 1 = true :=
  by decide +kernel
theorem assemble99 : Code.test atlas 8 (frame.build tiles) book 99 1 = true :=
  by decide +kernel
theorem assemble100 : Code.test atlas 8 (frame.build tiles) book 100 1 = true :=
  by decide +kernel
theorem assemble101 : Code.test atlas 8 (frame.build tiles) book 101 1 = true :=
  by decide +kernel
theorem assemble102 : Code.test atlas 8 (frame.build tiles) book 102 1 = true :=
  by decide +kernel
theorem assemble103 : Code.test atlas 8 (frame.build tiles) book 103 1 = true :=
  by decide +kernel
theorem assemble104 : Code.test atlas 8 (frame.build tiles) book 104 1 = true :=
  by decide +kernel
theorem assemble105 : Code.test atlas 8 (frame.build tiles) book 105 1 = true :=
  by decide +kernel
theorem assemble106 : Code.test atlas 8 (frame.build tiles) book 106 1 = true :=
  by decide +kernel
theorem assemble107 : Code.test atlas 8 (frame.build tiles) book 107 1 = true :=
  by decide +kernel

theorem block0 : Code.Part atlas 8 (frame.build tiles) book 0 108 :=
  (Code.parts (Code.parts (Code.parts (Code.parts (Code.parts (Code.parts
    (Code.certify assemble0) (Code.parts
    (Code.certify assemble1)
    (Code.certify assemble2))) (Code.parts
    (Code.certify assemble3) (Code.parts
    (Code.certify assemble4)
    (Code.certify assemble5)))) (Code.parts (Code.parts
    (Code.certify assemble6) (Code.parts
    (Code.certify assemble7)
    (Code.certify assemble8))) (Code.parts (Code.parts
    (Code.certify assemble9)
    (Code.certify assemble10)) (Code.parts
    (Code.certify assemble11)
    (Code.certify assemble12))))) (Code.parts (Code.parts (Code.parts
    (Code.certify assemble13) (Code.parts
    (Code.certify assemble14)
    (Code.certify assemble15))) (Code.parts (Code.parts
    (Code.certify assemble16)
    (Code.certify assemble17)) (Code.parts
    (Code.certify assemble18)
    (Code.certify assemble19)))) (Code.parts (Code.parts
    (Code.certify assemble20) (Code.parts
    (Code.certify assemble21)
    (Code.certify assemble22))) (Code.parts (Code.parts
    (Code.certify assemble23)
    (Code.certify assemble24)) (Code.parts
    (Code.certify assemble25)
    (Code.certify assemble26)))))) (Code.parts (Code.parts (Code.parts (Code.parts
    (Code.certify assemble27) (Code.parts
    (Code.certify assemble28)
    (Code.certify assemble29))) (Code.parts
    (Code.certify assemble30) (Code.parts
    (Code.certify assemble31)
    (Code.certify assemble32)))) (Code.parts (Code.parts
    (Code.certify assemble33) (Code.parts
    (Code.certify assemble34)
    (Code.certify assemble35))) (Code.parts (Code.parts
    (Code.certify assemble36)
    (Code.certify assemble37)) (Code.parts
    (Code.certify assemble38)
    (Code.certify assemble39))))) (Code.parts (Code.parts (Code.parts
    (Code.certify assemble40) (Code.parts
    (Code.certify assemble41)
    (Code.certify assemble42))) (Code.parts (Code.parts
    (Code.certify assemble43)
    (Code.certify assemble44)) (Code.parts
    (Code.certify assemble45)
    (Code.certify assemble46)))) (Code.parts (Code.parts
    (Code.certify assemble47) (Code.parts
    (Code.certify assemble48)
    (Code.certify assemble49))) (Code.parts (Code.parts
    (Code.certify assemble50)
    (Code.certify assemble51)) (Code.parts
    (Code.certify assemble52)
    (Code.certify assemble53))))))) (Code.parts (Code.parts (Code.parts (Code.parts (Code.parts
    (Code.certify assemble54) (Code.parts
    (Code.certify assemble55)
    (Code.certify assemble56))) (Code.parts
    (Code.certify assemble57) (Code.parts
    (Code.certify assemble58)
    (Code.certify assemble59)))) (Code.parts (Code.parts
    (Code.certify assemble60) (Code.parts
    (Code.certify assemble61)
    (Code.certify assemble62))) (Code.parts (Code.parts
    (Code.certify assemble63)
    (Code.certify assemble64)) (Code.parts
    (Code.certify assemble65)
    (Code.certify assemble66))))) (Code.parts (Code.parts (Code.parts
    (Code.certify assemble67) (Code.parts
    (Code.certify assemble68)
    (Code.certify assemble69))) (Code.parts (Code.parts
    (Code.certify assemble70)
    (Code.certify assemble71)) (Code.parts
    (Code.certify assemble72)
    (Code.certify assemble73)))) (Code.parts (Code.parts
    (Code.certify assemble74) (Code.parts
    (Code.certify assemble75)
    (Code.certify assemble76))) (Code.parts (Code.parts
    (Code.certify assemble77)
    (Code.certify assemble78)) (Code.parts
    (Code.certify assemble79)
    (Code.certify assemble80)))))) (Code.parts (Code.parts (Code.parts (Code.parts
    (Code.certify assemble81) (Code.parts
    (Code.certify assemble82)
    (Code.certify assemble83))) (Code.parts
    (Code.certify assemble84) (Code.parts
    (Code.certify assemble85)
    (Code.certify assemble86)))) (Code.parts (Code.parts
    (Code.certify assemble87) (Code.parts
    (Code.certify assemble88)
    (Code.certify assemble89))) (Code.parts (Code.parts
    (Code.certify assemble90)
    (Code.certify assemble91)) (Code.parts
    (Code.certify assemble92)
    (Code.certify assemble93))))) (Code.parts (Code.parts (Code.parts
    (Code.certify assemble94) (Code.parts
    (Code.certify assemble95)
    (Code.certify assemble96))) (Code.parts (Code.parts
    (Code.certify assemble97)
    (Code.certify assemble98)) (Code.parts
    (Code.certify assemble99)
    (Code.certify assemble100)))) (Code.parts (Code.parts
    (Code.certify assemble101) (Code.parts
    (Code.certify assemble102)
    (Code.certify assemble103))) (Code.parts (Code.parts
    (Code.certify assemble104)
    (Code.certify assemble105)) (Code.parts
    (Code.certify assemble106)
    (Code.certify assemble107))))))))

end Tile.Patches.Square
end Nematic
