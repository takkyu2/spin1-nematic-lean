module

public import Nematic.TileFrame
public import Nematic.Vocabulary
public import Nematic.TableFork

/-!
# The fork support, embeddings and spatial averages
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace Nematic


namespace Tile.Patches.Fork
open Stencil Stencil.Square Catalog

set_option maxRecDepth 8000
set_option maxHeartbeats 0

def sites : Fin 9 ↪ Cell where
  toFun i := if i.val = 0 then (1,0) else
    if i.val = 1 then (3,0) else
    if i.val = 2 then (0,1) else
    if i.val = 3 then (1,1) else
    if i.val = 4 then (2,1) else
    if i.val = 5 then (3,1) else
    if i.val = 6 then (4,1) else
    if i.val = 7 then (1,2) else
    (3,2)
  inj' := by
    intro x y
    fin_cases x <;> fin_cases y <;> decide +kernel

def axisX : Axis 9 where
  map i := if i.val = 0 then 1 else if i.val = 1 then 0 else if i.val = 2 then 6 else if i.val = 3 then 5 else if i.val = 4 then 4 else if i.val = 5 then 3 else if i.val = 6 then 2 else if i.val = 7 then 8 else 7
  inv := by decide +kernel

def axisY : Axis 9 where
  map i := if i.val = 0 then 7 else if i.val = 1 then 8 else if i.val = 2 then 2 else if i.val = 3 then 3 else if i.val = 4 then 4 else if i.val = 5 then 5 else if i.val = 6 then 6 else if i.val = 7 then 0 else 1
  inv := by decide +kernel

def axisZ : Axis 9 where
  map i := i
  inv := by decide +kernel

def frame : Frame 9 where
  useX := true
  useZ := false
  x := axisX
  y := axisY
  z := axisZ
  neutral := by decide +kernel
  comm := by decide +kernel

theorem fitted : frame.Fits sites :=
  ⟨⟨false,true,false,(4,0),by decide +kernel⟩,
    ⟨false,false,true,(0,2),by decide +kernel⟩,
    ⟨false,false,false,(0,0),by decide +kernel⟩⟩

def site0 : Four ↪ Fin 9 where
  toFun i := if i.val = 0 then 0 else if i.val = 1 then 2 else if i.val = 2 then 3 else 4
  inj' := by
    intro a b
    fin_cases a <;> fin_cases b <;> decide +kernel

def site1 : Four ↪ Fin 9 where
  toFun i := if i.val = 0 then 0 else if i.val = 1 then 3 else if i.val = 2 then 4 else 5
  inj' := by
    intro a b
    fin_cases a <;> fin_cases b <;> decide +kernel

def site2 : Four ↪ Fin 9 where
  toFun i := if i.val = 0 then 0 else if i.val = 1 then 2 else if i.val = 2 then 3 else 7
  inj' := by
    intro a b
    fin_cases a <;> fin_cases b <;> decide +kernel

def site3 : Four ↪ Fin 9 where
  toFun i := if i.val = 0 then 2 else if i.val = 1 then 3 else if i.val = 2 then 4 else 5
  inj' := by
    intro a b
    fin_cases a <;> fin_cases b <;> decide +kernel

def site4 : Four ↪ Fin 9 where
  toFun i := if i.val = 0 then 0 else if i.val = 1 then 3 else if i.val = 2 then 5 else 6
  inj' := by
    intro a b
    fin_cases a <;> fin_cases b <;> decide +kernel

def site5 : Four ↪ Fin 9 where
  toFun i := if i.val = 0 then 0 else if i.val = 1 then 1 else if i.val = 2 then 3 else 5
  inj' := by
    intro a b
    fin_cases a <;> fin_cases b <;> decide +kernel

def site6 : Four ↪ Fin 9 where
  toFun i := if i.val = 0 then 0 else if i.val = 1 then 3 else if i.val = 2 then 5 else 8
  inj' := by
    intro a b
    fin_cases a <;> fin_cases b <;> decide +kernel

def site7 : Four ↪ Fin 9 where
  toFun i := if i.val = 0 then 0 else if i.val = 1 then 3 else if i.val = 2 then 4 else 7
  inj' := by
    intro a b
    fin_cases a <;> fin_cases b <;> decide +kernel

def site8 : Four ↪ Fin 9 where
  toFun i := if i.val = 0 then 0 else if i.val = 1 then 1 else if i.val = 2 then 2 else 6
  inj' := by
    intro a b
    fin_cases a <;> fin_cases b <;> decide +kernel

def tiles : Deck 9 := [
  ⟨site0,fork0⟩,
  ⟨site1,fork1⟩,
  ⟨site2,fork2⟩,
  ⟨site3,fork3⟩,
  ⟨site4,fork4⟩,
  ⟨site5,fork5⟩,
  ⟨site6,fork6⟩,
  ⟨site7,fork7⟩,
  ⟨site8,fork8⟩]

theorem valid_tiles : valid tiles := by
  simp [valid,tiles,fork0_valid,fork1_valid,fork2_valid,fork3_valid,fork4_valid,fork5_valid,fork6_valid,fork7_valid,fork8_valid]

theorem placed_ok : aligned sites bank tiles = true := by decide +kernel

end Tile.Patches.Fork
end Nematic
