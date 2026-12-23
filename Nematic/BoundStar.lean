module

public import Nematic.CoverStar
public import Nematic.Charges
public import Nematic.CheckStarPage0
public import Nematic.CheckStarPage1
public import Nematic.CheckStarPage2
public import Nematic.CheckStarPage3
public import Nematic.AssembleStar

/-!
# The lower bound from the star support
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace Nematic


namespace Tile.Patches.Star
open Gram Ledger Stencil Stencil.Square

theorem gram : ∀ q < frame.count, ValidRows atlas.dim 105327600000000 (book q) := by
  intro q hq
  change q < 4 at hq
  interval_cases q
  · exact Gram.Catalog.StarPage0.positive
  · exact Gram.Catalog.StarPage1.positive
  · exact Gram.Catalog.StarPage2.positive
  · exact Gram.Catalog.StarPage3.positive

theorem checked : atlas.Certified frame tiles 105327600000000 book := by
  have assembled : Code.Part atlas 4 (frame.build tiles) book 0 46 :=
    block
  exact ⟨coverage, Code.pages coverage (by decide +kernel) assembled, fixed, gram⟩

theorem lower {ω : State} (ht : TI ω) (hs : PointGroup.Symmetric ω) :
    -438865/1000000 ≤ value (seen ω) (codes tiles) / (scale:ℝ) := by
  have h := Frame.bound ht hs fitted placed_ok _ (checked.operator_positive valid_tiles)
  rw [show frame.factor = 4 by decide +kernel] at h
  unfold seen scale
  push_cast at h ⊢
  linarith only [h]

end Tile.Patches.Star
end Nematic
