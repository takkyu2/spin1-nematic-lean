module

public import Nematic.Charges
public import Nematic.PatchTail
public import Nematic.PatchSquare
public import Nematic.PatchFork
public import Nematic.PatchRect
public import Nematic.PatchStar

/-!
# Exact totals of all local charges in the two interpolating bounds
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace Nematic


namespace Tile.Patches
open Ledger Stencil.Square

def first : Row := codes Tail.tiles ++ codes Square.tiles ++ codes Fork.tiles
def second : Row := codes Rect.tiles ++ codes Star.tiles

set_option maxRecDepth 32768
set_option maxHeartbeats 0

theorem first_value (f : ℕ → ℝ) : value f mainRow =
    value f (codes Tail.tiles) + value f (codes Square.tiles) +
    value f (codes Fork.tiles) := by
  have h : value f mainRow = value f first :=
    Ledger.congr (b:=2^64) (by decide +kernel) (by decide +kernel) _
  rw [h,first,Tile.value_append,Tile.value_append]

theorem second_value (f : ℕ → ℝ) : value f changeRow =
    value f (codes Rect.tiles) + value f (codes Star.tiles) := by
  have h : value f changeRow = value f second :=
    Ledger.congr (b:=2^64) (by decide +kernel) (by decide +kernel) _
  rw [h,second,Tile.value_append]

end Tile.Patches
end Nematic
