module

public import Nematic.TileFrame
public import Nematic.Vocabulary
public import Nematic.TailHead
public import Nematic.TableTailA
public import Nematic.TableTailB
public import Nematic.TableTailC

/-!
# The tail support, embeddings and spatial averages
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace Nematic


namespace Tile.Patches.Tail
open Stencil Stencil.Square Catalog

set_option maxRecDepth 8000
set_option maxHeartbeats 0

def sites : Fin 9 ↪ Cell where
  toFun i := if i.val = 0 then (2,0) else
    if i.val = 1 then (3,0) else
    if i.val = 2 then (0,1) else
    if i.val = 3 then (1,1) else
    if i.val = 4 then (2,1) else
    if i.val = 5 then (3,1) else
    if i.val = 6 then (4,1) else
    if i.val = 7 then (2,2) else
    (3,2)
  inj' := by
    intro x y
    fin_cases x <;> fin_cases y <;> decide +kernel

def axisX : Axis 9 where
  map i := i
  inv := by decide +kernel

def axisY : Axis 9 where
  map i := if i.val = 0 then 7 else if i.val = 1 then 8 else if i.val = 2 then 2 else if i.val = 3 then 3 else if i.val = 4 then 4 else if i.val = 5 then 5 else if i.val = 6 then 6 else if i.val = 7 then 0 else 1
  inv := by decide +kernel

def axisZ : Axis 9 where
  map i := i
  inv := by decide +kernel

def frame : Frame 9 where
  useX := false
  useZ := false
  x := axisX
  y := axisY
  z := axisZ
  neutral := by decide +kernel
  comm := by decide +kernel

theorem fitted : frame.Fits sites :=
  ⟨⟨false,false,false,(0,0),by decide +kernel⟩,
    ⟨false,false,true,(0,2),by decide +kernel⟩,
    ⟨false,false,false,(0,0),by decide +kernel⟩⟩

def site0 : Four ↪ Fin 9 where
  toFun i := if i.val = 0 then 0 else if i.val = 1 then 1 else if i.val = 2 then 4 else 5
  inj' := by
    intro a b
    fin_cases a <;> fin_cases b <;> decide +kernel

def site1 : Four ↪ Fin 9 where
  toFun i := if i.val = 0 then 0 else if i.val = 1 then 2 else if i.val = 2 then 3 else 4
  inj' := by
    intro a b
    fin_cases a <;> fin_cases b <;> decide +kernel

def site2 : Four ↪ Fin 9 where
  toFun i := if i.val = 0 then 3 else if i.val = 1 then 4 else if i.val = 2 then 5 else 6
  inj' := by
    intro a b
    fin_cases a <;> fin_cases b <;> decide +kernel

def site3 : Four ↪ Fin 9 where
  toFun i := if i.val = 0 then 1 else if i.val = 1 then 5 else if i.val = 2 then 6 else 8
  inj' := by
    intro a b
    fin_cases a <;> fin_cases b <;> decide +kernel

def site4 : Four ↪ Fin 9 where
  toFun i := if i.val = 0 then 0 else if i.val = 1 then 4 else if i.val = 2 then 7 else 8
  inj' := by
    intro a b
    fin_cases a <;> fin_cases b <;> decide +kernel

def site5 : Four ↪ Fin 9 where
  toFun i := if i.val = 0 then 1 else if i.val = 1 then 2 else if i.val = 2 then 3 else 5
  inj' := by
    intro a b
    fin_cases a <;> fin_cases b <;> decide +kernel

def site6 : Four ↪ Fin 9 where
  toFun i := if i.val = 0 then 0 else if i.val = 1 then 1 else if i.val = 2 then 5 else 6
  inj' := by
    intro a b
    fin_cases a <;> fin_cases b <;> decide +kernel

def site7 : Four ↪ Fin 9 where
  toFun i := if i.val = 0 then 0 else if i.val = 1 then 3 else if i.val = 2 then 4 else 5
  inj' := by
    intro a b
    fin_cases a <;> fin_cases b <;> decide +kernel

def site8 : Four ↪ Fin 9 where
  toFun i := if i.val = 0 then 0 else if i.val = 1 then 1 else if i.val = 2 then 4 else 7
  inj' := by
    intro a b
    fin_cases a <;> fin_cases b <;> decide +kernel

def site9 : Four ↪ Fin 9 where
  toFun i := if i.val = 0 then 0 else if i.val = 1 then 1 else if i.val = 2 then 5 else 8
  inj' := by
    intro a b
    fin_cases a <;> fin_cases b <;> decide +kernel

def site10 : Four ↪ Fin 9 where
  toFun i := if i.val = 0 then 1 else if i.val = 1 then 4 else if i.val = 2 then 5 else 6
  inj' := by
    intro a b
    fin_cases a <;> fin_cases b <;> decide +kernel

def site11 : Four ↪ Fin 9 where
  toFun i := if i.val = 0 then 0 else if i.val = 1 then 1 else if i.val = 2 then 3 else 4
  inj' := by
    intro a b
    fin_cases a <;> fin_cases b <;> decide +kernel

def site12 : Four ↪ Fin 9 where
  toFun i := if i.val = 0 then 0 else if i.val = 1 then 4 else if i.val = 2 then 5 else 6
  inj' := by
    intro a b
    fin_cases a <;> fin_cases b <;> decide +kernel

def site13 : Four ↪ Fin 9 where
  toFun i := if i.val = 0 then 0 else if i.val = 1 then 4 else if i.val = 2 then 5 else 8
  inj' := by
    intro a b
    fin_cases a <;> fin_cases b <;> decide +kernel

def site14 : Four ↪ Fin 9 where
  toFun i := if i.val = 0 then 1 else if i.val = 1 then 3 else if i.val = 2 then 4 else 5
  inj' := by
    intro a b
    fin_cases a <;> fin_cases b <;> decide +kernel

def site15 : Four ↪ Fin 9 where
  toFun i := if i.val = 0 then 2 else if i.val = 1 then 3 else if i.val = 2 then 4 else 5
  inj' := by
    intro a b
    fin_cases a <;> fin_cases b <;> decide +kernel

def site16 : Four ↪ Fin 9 where
  toFun i := if i.val = 0 then 0 else if i.val = 1 then 3 else if i.val = 2 then 4 else 7
  inj' := by
    intro a b
    fin_cases a <;> fin_cases b <;> decide +kernel

def site17 : Four ↪ Fin 9 where
  toFun i := if i.val = 0 then 0 else if i.val = 1 then 4 else if i.val = 2 then 5 else 7
  inj' := by
    intro a b
    fin_cases a <;> fin_cases b <;> decide +kernel

def site18 : Four ↪ Fin 9 where
  toFun i := if i.val = 0 then 1 else if i.val = 1 then 4 else if i.val = 2 then 5 else 8
  inj' := by
    intro a b
    fin_cases a <;> fin_cases b <;> decide +kernel

def site19 : Four ↪ Fin 9 where
  toFun i := if i.val = 0 then 0 else if i.val = 1 then 1 else if i.val = 2 then 7 else 8
  inj' := by
    intro a b
    fin_cases a <;> fin_cases b <;> decide +kernel

def site20 : Four ↪ Fin 9 where
  toFun i := if i.val = 0 then 0 else if i.val = 1 then 1 else if i.val = 2 then 2 else 3
  inj' := by
    intro a b
    fin_cases a <;> fin_cases b <;> decide +kernel

def site21 : Four ↪ Fin 9 where
  toFun i := if i.val = 0 then 0 else if i.val = 1 then 1 else if i.val = 2 then 2 else 6
  inj' := by
    intro a b
    fin_cases a <;> fin_cases b <;> decide +kernel

def tiles : Deck 9 := [
  ⟨site0,tail0⟩,
  ⟨site1,tail1⟩,
  ⟨site2,tail2⟩,
  ⟨site3,tail3⟩,
  ⟨site4,tail4⟩,
  ⟨site5,tail5⟩,
  ⟨site6,tail6⟩,
  ⟨site7,tail7⟩,
  ⟨site8,tail8⟩,
  ⟨site9,tail9⟩,
  ⟨site10,tail10⟩,
  ⟨site11,tail11⟩,
  ⟨site12,tail12⟩,
  ⟨site13,tail13⟩,
  ⟨site14,tail14⟩,
  ⟨site15,tail15⟩,
  ⟨site16,tail16⟩,
  ⟨site17,tail17⟩,
  ⟨site18,tail18⟩,
  ⟨site19,tail19⟩,
  ⟨site20,tail20⟩,
  ⟨site21,tail21⟩]

theorem valid_tiles : valid tiles := by
  simp [valid,tiles,tail0_valid,tail1_valid,tail2_valid,tail3_valid,tail4_valid,tail5_valid,tail6_valid,tail7_valid,tail8_valid,tail9_valid,tail10_valid,tail11_valid,tail12_valid,tail13_valid,tail14_valid,tail15_valid,tail16_valid,tail17_valid,tail18_valid,tail19_valid,tail20_valid,tail21_valid]

theorem placed_ok : aligned sites bank tiles = true := by decide +kernel

end Tile.Patches.Tail
end Nematic
