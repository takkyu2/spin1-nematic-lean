module

public import Nematic.CoverRect
public import Nematic.Charges
public import Nematic.CheckRectPage0
public import Nematic.CheckRectPage1
public import Nematic.CheckRectPage2
public import Nematic.CheckRectPage3
public import Nematic.CheckRectPage4
public import Nematic.CheckRectPage5
public import Nematic.CheckRectPage6
public import Nematic.CheckRectPage7
public import Nematic.AssembleRect

/-!
# The lower bound from the rect support
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace Nematic


namespace Tile.Patches.Rect
open Gram Ledger Stencil Stencil.Square

theorem gram : ∀ q < frame.count, ValidRows atlas.dim 213280800000000 (book q) := by
  intro q hq
  change q < 8 at hq
  interval_cases q
  · exact Gram.Catalog.RectPage0.positive
  · exact Gram.Catalog.RectPage1.positive
  · exact Gram.Catalog.RectPage2.positive
  · exact Gram.Catalog.RectPage3.positive
  · exact Gram.Catalog.RectPage4.positive
  · exact Gram.Catalog.RectPage5.positive
  · exact Gram.Catalog.RectPage6.positive
  · exact Gram.Catalog.RectPage7.positive

theorem checked : atlas.Certified frame tiles 213280800000000 book := by
  have assembled : Code.Part atlas 8 (frame.build tiles) book 0 29 :=
    block
  exact ⟨coverage, Code.pages coverage (by decide +kernel) assembled, fixed, gram⟩

theorem lower {ω : State} (ht : TI ω) (hs : PointGroup.Symmetric ω) :
    -444335/1000000 ≤ value (seen ω) (codes tiles) / (scale:ℝ) := by
  have h := Frame.bound ht hs fitted placed_ok _ (checked.operator_positive valid_tiles)
  rw [show frame.factor = 8 by decide +kernel] at h
  unfold seen scale
  push_cast at h ⊢
  linarith only [h]

end Tile.Patches.Rect
end Nematic
