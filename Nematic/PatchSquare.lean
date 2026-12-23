module

public import Nematic.TileFrame
public import Nematic.Vocabulary
public import Nematic.TableSquareA
public import Nematic.TableSquareB

/-!
# The square support, embeddings and spatial averages
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace Nematic


namespace Tile.Patches.Square
open Stencil Stencil.Square Catalog

set_option maxRecDepth 8000
set_option maxHeartbeats 0

def sites : Fin 9 ↪ Cell where
  toFun i := if i.val = 0 then (0,0) else
    if i.val = 1 then (1,0) else
    if i.val = 2 then (2,0) else
    if i.val = 3 then (0,1) else
    if i.val = 4 then (1,1) else
    if i.val = 5 then (2,1) else
    if i.val = 6 then (0,2) else
    if i.val = 7 then (1,2) else
    (2,2)
  inj' := by
    intro x y
    fin_cases x <;> fin_cases y <;> decide +kernel

def axisX : Axis 9 where
  map i := if i.val = 0 then 2 else if i.val = 1 then 1 else if i.val = 2 then 0 else if i.val = 3 then 5 else if i.val = 4 then 4 else if i.val = 5 then 3 else if i.val = 6 then 8 else if i.val = 7 then 7 else 6
  inv := by decide +kernel

def axisY : Axis 9 where
  map i := if i.val = 0 then 6 else if i.val = 1 then 7 else if i.val = 2 then 8 else if i.val = 3 then 3 else if i.val = 4 then 4 else if i.val = 5 then 5 else if i.val = 6 then 0 else if i.val = 7 then 1 else 2
  inv := by decide +kernel

def axisZ : Axis 9 where
  map i := if i.val = 0 then 0 else if i.val = 1 then 3 else if i.val = 2 then 6 else if i.val = 3 then 1 else if i.val = 4 then 4 else if i.val = 5 then 7 else if i.val = 6 then 2 else if i.val = 7 then 5 else 8
  inv := by decide +kernel

def frame : Frame 9 where
  useX := true
  useZ := true
  x := axisX
  y := axisY
  z := axisZ
  neutral := by decide +kernel
  comm := by decide +kernel

theorem fitted : frame.Fits sites :=
  ⟨⟨false,true,false,(2,0),by decide +kernel⟩,
    ⟨false,false,true,(0,2),by decide +kernel⟩,
    ⟨true,false,false,(0,0),by decide +kernel⟩⟩

def site0 : Four ↪ Fin 9 where
  toFun i := if i.val = 0 then 0 else if i.val = 1 then 1 else if i.val = 2 then 3 else 4
  inj' := by
    intro a b
    fin_cases a <;> fin_cases b <;> decide +kernel

def site1 : Four ↪ Fin 9 where
  toFun i := if i.val = 0 then 0 else if i.val = 1 then 1 else if i.val = 2 then 2 else 5
  inj' := by
    intro a b
    fin_cases a <;> fin_cases b <;> decide +kernel

def site2 : Four ↪ Fin 9 where
  toFun i := if i.val = 0 then 0 else if i.val = 1 then 1 else if i.val = 2 then 4 else 7
  inj' := by
    intro a b
    fin_cases a <;> fin_cases b <;> decide +kernel

def site3 : Four ↪ Fin 9 where
  toFun i := if i.val = 0 then 0 else if i.val = 1 then 1 else if i.val = 2 then 5 else 8
  inj' := by
    intro a b
    fin_cases a <;> fin_cases b <;> decide +kernel

def site4 : Four ↪ Fin 9 where
  toFun i := if i.val = 0 then 0 else if i.val = 1 then 1 else if i.val = 2 then 4 else 5
  inj' := by
    intro a b
    fin_cases a <;> fin_cases b <;> decide +kernel

def site5 : Four ↪ Fin 9 where
  toFun i := if i.val = 0 then 0 else if i.val = 1 then 1 else if i.val = 2 then 2 else 4
  inj' := by
    intro a b
    fin_cases a <;> fin_cases b <;> decide +kernel

def site6 : Four ↪ Fin 9 where
  toFun i := if i.val = 0 then 1 else if i.val = 1 then 3 else if i.val = 2 then 4 else 5
  inj' := by
    intro a b
    fin_cases a <;> fin_cases b <;> decide +kernel

def site7 : Four ↪ Fin 9 where
  toFun i := if i.val = 0 then 0 else if i.val = 1 then 1 else if i.val = 2 then 3 else 6
  inj' := by
    intro a b
    fin_cases a <;> fin_cases b <;> decide +kernel

def site8 : Four ↪ Fin 9 where
  toFun i := if i.val = 0 then 0 else if i.val = 1 then 3 else if i.val = 2 then 4 else 5
  inj' := by
    intro a b
    fin_cases a <;> fin_cases b <;> decide +kernel

def site9 : Four ↪ Fin 9 where
  toFun i := if i.val = 0 then 1 else if i.val = 1 then 3 else if i.val = 2 then 4 else 7
  inj' := by
    intro a b
    fin_cases a <;> fin_cases b <;> decide +kernel

def site10 : Four ↪ Fin 9 where
  toFun i := if i.val = 0 then 0 else if i.val = 1 then 1 else if i.val = 2 then 6 else 7
  inj' := by
    intro a b
    fin_cases a <;> fin_cases b <;> decide +kernel

def site11 : Four ↪ Fin 9 where
  toFun i := if i.val = 0 then 0 else if i.val = 1 then 1 else if i.val = 2 then 7 else 8
  inj' := by
    intro a b
    fin_cases a <;> fin_cases b <;> decide +kernel

def site12 : Four ↪ Fin 9 where
  toFun i := if i.val = 0 then 0 else if i.val = 1 then 1 else if i.val = 2 then 2 else 3
  inj' := by
    intro a b
    fin_cases a <;> fin_cases b <;> decide +kernel

def tiles : Deck 9 := [
  ⟨site0,square0⟩,
  ⟨site1,square1⟩,
  ⟨site2,square2⟩,
  ⟨site3,square3⟩,
  ⟨site4,square4⟩,
  ⟨site5,square5⟩,
  ⟨site6,square6⟩,
  ⟨site7,square7⟩,
  ⟨site8,square8⟩,
  ⟨site9,square9⟩,
  ⟨site10,square10⟩,
  ⟨site11,square11⟩,
  ⟨site12,square12⟩]

theorem valid_tiles : valid tiles := by
  simp [valid,tiles,square0_valid,square1_valid,square2_valid,square3_valid,square4_valid,square5_valid,square6_valid,square7_valid,square8_valid,square9_valid,square10_valid,square11_valid,square12_valid]

theorem placed_ok : aligned sites bank tiles = true := by decide +kernel

end Tile.Patches.Square
end Nematic
