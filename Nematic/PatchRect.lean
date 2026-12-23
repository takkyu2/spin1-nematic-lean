module

public import Nematic.TileFrame
public import Nematic.Vocabulary
public import Nematic.TableRect

/-!
# The rect support, embeddings and spatial averages
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace Nematic


namespace Tile.Patches.Rect
open Stencil Stencil.Square Catalog

set_option maxRecDepth 8000
set_option maxHeartbeats 0

def sites : Fin 6 ↪ Cell where
  toFun i := if i.val = 0 then (0,0) else
    if i.val = 1 then (1,0) else
    if i.val = 2 then (2,0) else
    if i.val = 3 then (0,1) else
    if i.val = 4 then (1,1) else
    (2,1)
  inj' := by
    intro x y
    fin_cases x <;> fin_cases y <;> decide +kernel

def axisX : Axis 6 where
  map i := if i.val = 0 then 2 else if i.val = 1 then 1 else if i.val = 2 then 0 else if i.val = 3 then 5 else if i.val = 4 then 4 else 3
  inv := by decide +kernel

def axisY : Axis 6 where
  map i := if i.val = 0 then 3 else if i.val = 1 then 4 else if i.val = 2 then 5 else if i.val = 3 then 0 else if i.val = 4 then 1 else 2
  inv := by decide +kernel

def axisZ : Axis 6 where
  map i := i
  inv := by decide +kernel

def frame : Frame 6 where
  useX := true
  useZ := false
  x := axisX
  y := axisY
  z := axisZ
  neutral := by decide +kernel
  comm := by decide +kernel

theorem fitted : frame.Fits sites :=
  ⟨⟨false,true,false,(2,0),by decide +kernel⟩,
    ⟨false,false,true,(0,1),by decide +kernel⟩,
    ⟨false,false,false,(0,0),by decide +kernel⟩⟩

def site0 : Four ↪ Fin 6 where
  toFun i := if i.val = 0 then 0 else if i.val = 1 then 1 else if i.val = 2 then 3 else 4
  inj' := by
    intro a b
    fin_cases a <;> fin_cases b <;> decide +kernel

def site1 : Four ↪ Fin 6 where
  toFun i := if i.val = 0 then 0 else if i.val = 1 then 1 else if i.val = 2 then 2 else 4
  inj' := by
    intro a b
    fin_cases a <;> fin_cases b <;> decide +kernel

def site2 : Four ↪ Fin 6 where
  toFun i := if i.val = 0 then 0 else if i.val = 1 then 1 else if i.val = 2 then 2 else 5
  inj' := by
    intro a b
    fin_cases a <;> fin_cases b <;> decide +kernel

def site3 : Four ↪ Fin 6 where
  toFun i := if i.val = 0 then 0 else if i.val = 1 then 1 else if i.val = 2 then 2 else 3
  inj' := by
    intro a b
    fin_cases a <;> fin_cases b <;> decide +kernel

def site4 : Four ↪ Fin 6 where
  toFun i := if i.val = 0 then 0 else if i.val = 1 then 1 else if i.val = 2 then 4 else 5
  inj' := by
    intro a b
    fin_cases a <;> fin_cases b <;> decide +kernel

def tiles : Deck 6 := [
  ⟨site0,rect0⟩,
  ⟨site1,rect1⟩,
  ⟨site2,rect2⟩,
  ⟨site3,rect3⟩,
  ⟨site4,rect4⟩]

theorem valid_tiles : valid tiles := by
  simp [valid,tiles,rect0_valid,rect1_valid,rect2_valid,rect3_valid,rect4_valid]

theorem placed_ok : aligned sites bank tiles = true := by decide +kernel

end Tile.Patches.Rect
end Nematic
