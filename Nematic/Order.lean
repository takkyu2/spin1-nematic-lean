module

public import Nematic.Interval
public import Nematic.Collect
public import Nematic.BoundTail
public import Nematic.BoundSquare
public import Nematic.BoundFork
public import Nematic.BoundRect
public import Nematic.BoundStar

/-!
# Zero-temperature long-range quadrupole order on the square lattice
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace Nematic


namespace Tile.Patches
open Ledger Stencil.Square
variable {ω : State} {J K : ℝ}

theorem first_bound (ht : TI ω) (hs : PointGroup.Symmetric ω) :
    -757400/1000000 ≤ value (seen ω) mainRow / (scale:ℝ) := by
  rw [first_value,add_div,add_div]
  linarith only [Tail.lower ht hs,Square.lower ht hs,Fork.lower ht hs]

theorem second_bound (ht : TI ω) (hs : PointGroup.Symmetric ω) :
    -883200/1000000 ≤ value (seen ω) changeRow / (scale:ℝ) := by
  rw [second_value,add_div]
  linarith only [Rect.lower ht hs,Star.lower ht hs]

theorem tensor_minimum (hm : Minimizes J K ω) (hk : 0 < K)
    (ha : -1/2 ≤ J/K) (hb : J/K ≤ -979/2000) : 1/250 ≤ bragg ω := by
  obtain ⟨ν,hn,hs,he⟩ := PointGroup.symmetric_minimum (hm.normalized hk)
  rw [← he]
  exact sufficient hn hs ha hb (first_bound hn.1 hs) (second_bound hn.1 hs)

end Tile.Patches
end Nematic
