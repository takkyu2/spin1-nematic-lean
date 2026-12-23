module

public import Nematic.CoverTail
public import Nematic.Charges
public import Nematic.CheckTailPage0
public import Nematic.CheckTailPage1
public import Nematic.CheckTailPage2
public import Nematic.CheckTailPage3
public import Nematic.AssembleTail0
public import Nematic.AssembleTail1
public import Nematic.AssembleTail2
public import Nematic.AssembleTail3
public import Nematic.AssembleTail4
public import Nematic.AssembleTail5

/-!
# The lower bound from the tail support
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace Nematic


namespace Tile.Patches.Tail
open Gram Ledger Stencil Stencil.Square

theorem gram : ∀ q < frame.count, ValidRows atlas.dim 127629600000000 (book q) := by
  intro q hq
  change q < 4 at hq
  interval_cases q
  · exact Gram.Catalog.TailPage0.positive
  · exact Gram.Catalog.TailPage1.positive
  · exact Gram.Catalog.TailPage2.positive
  · exact Gram.Catalog.TailPage3.positive

theorem checked : atlas.Certified frame tiles 127629600000000 book := by
  have assembled : Code.Part atlas 4 (frame.build tiles) book 0 858 :=
    (Code.parts (Code.parts block0 (Code.parts block1 block2)) (Code.parts block3 (Code.parts block4 block5)))
  exact ⟨coverage, Code.pages coverage (by decide +kernel) assembled, fixed, gram⟩

theorem lower {ω : State} (ht : TI ω) (hs : PointGroup.Symmetric ω) :
    -531790/1000000 ≤ value (seen ω) (codes tiles) / (scale:ℝ) := by
  have h := Frame.bound ht hs fitted placed_ok _ (checked.operator_positive valid_tiles)
  rw [show frame.factor = 4 by decide +kernel] at h
  unfold seen scale
  push_cast at h ⊢
  linarith only [h]

end Tile.Patches.Tail
end Nematic
