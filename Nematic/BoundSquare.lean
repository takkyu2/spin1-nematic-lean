module

public import Nematic.CoverSquare
public import Nematic.Charges
public import Nematic.CheckSquarePage0
public import Nematic.CheckSquarePage1
public import Nematic.CheckSquarePage2
public import Nematic.CheckSquarePage3
public import Nematic.CheckSquarePage4
public import Nematic.CheckSquarePage5
public import Nematic.CheckSquarePage6
public import Nematic.CheckSquarePage7
public import Nematic.AssembleSquare0
public import Nematic.AssembleSquare1
public import Nematic.AssembleSquare2
public import Nematic.AssembleSquare3

/-!
# The lower bound from the square support
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace Nematic


namespace Tile.Patches.Square
open Gram Ledger Stencil Stencil.Square

theorem gram : ∀ q < frame.count, ValidRows atlas.dim 30361920000000 (book q) := by
  intro q hq
  change q < 8 at hq
  interval_cases q
  · exact Gram.Catalog.SquarePage0.positive
  · exact Gram.Catalog.SquarePage1.positive
  · exact Gram.Catalog.SquarePage2.positive
  · exact Gram.Catalog.SquarePage3.positive
  · exact Gram.Catalog.SquarePage4.positive
  · exact Gram.Catalog.SquarePage5.positive
  · exact Gram.Catalog.SquarePage6.positive
  · exact Gram.Catalog.SquarePage7.positive

theorem checked : atlas.Certified frame tiles 30361920000000 book := by
  have assembled : Code.Part atlas 8 (frame.build tiles) book 0 433 :=
    (Code.parts (Code.parts block0 block1) (Code.parts block2 block3))
  exact ⟨coverage, Code.pages coverage (by decide +kernel) assembled, fixed, gram⟩

theorem lower {ω : State} (ht : TI ω) (hs : PointGroup.Symmetric ω) :
    -31627/1000000 ≤ value (seen ω) (codes tiles) / (scale:ℝ) := by
  have h := Frame.bound ht hs fitted placed_ok _ (checked.operator_positive valid_tiles)
  rw [show frame.factor = 16 by decide +kernel] at h
  unfold seen scale
  push_cast at h ⊢
  linarith only [h]

end Tile.Patches.Square
end Nematic
