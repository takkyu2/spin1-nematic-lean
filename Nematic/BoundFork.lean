module

public import Nematic.CoverFork
public import Nematic.Charges
public import Nematic.CheckForkPage0
public import Nematic.CheckForkPage1
public import Nematic.CheckForkPage2
public import Nematic.CheckForkPage3
public import Nematic.CheckForkPage4
public import Nematic.CheckForkPage5
public import Nematic.CheckForkPage6
public import Nematic.CheckForkPage7
public import Nematic.AssembleFork0
public import Nematic.AssembleFork1
public import Nematic.AssembleFork2

/-!
# The lower bound from the fork support
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace Nematic


namespace Tile.Patches.Fork
open Gram Ledger Stencil Stencil.Square

theorem gram : ∀ q < frame.count, ValidRows atlas.dim 93111840000000 (book q) := by
  intro q hq
  change q < 8 at hq
  interval_cases q
  · exact Gram.Catalog.ForkPage0.positive
  · exact Gram.Catalog.ForkPage1.positive
  · exact Gram.Catalog.ForkPage2.positive
  · exact Gram.Catalog.ForkPage3.positive
  · exact Gram.Catalog.ForkPage4.positive
  · exact Gram.Catalog.ForkPage5.positive
  · exact Gram.Catalog.ForkPage6.positive
  · exact Gram.Catalog.ForkPage7.positive

theorem checked : atlas.Certified frame tiles 93111840000000 book := by
  have assembled : Code.Part atlas 8 (frame.build tiles) book 0 454 :=
    (Code.parts block0 (Code.parts block1 block2))
  exact ⟨coverage, Code.pages coverage (by decide +kernel) assembled, fixed, gram⟩

theorem lower {ω : State} (ht : TI ω) (hs : PointGroup.Symmetric ω) :
    -193983/1000000 ≤ value (seen ω) (codes tiles) / (scale:ℝ) := by
  have h := Frame.bound ht hs fitted placed_ok _ (checked.operator_positive valid_tiles)
  rw [show frame.factor = 8 by decide +kernel] at h
  unfold seen scale
  push_cast at h ⊢
  linarith only [h]

end Tile.Patches.Fork
end Nematic
