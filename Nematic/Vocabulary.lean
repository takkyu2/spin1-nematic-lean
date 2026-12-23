module

public import Nematic.Letters

/-!
# The local words and the two neighborhoods for stationarity
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace Nematic


namespace Stencil.Square

set_option maxRecDepth 6000
set_option maxHeartbeats 5000000

def entries : List (Chain Cell) := [
  [],
  [],
  [(false,(0,0),(1,0))],
  [(true,(0,0),(1,0))],
  [(false,(0,0),(1,1))],
  [(true,(0,0),(1,1))],
  [(false,(0,0),(2,0))],
  [(true,(0,0),(2,0))],
  [(false,(0,0),(2,1))],
  [(true,(0,0),(2,1))],
  [(false,(0,0),(2,2))],
  [(true,(0,0),(2,2))],
  [(false,(0,0),(3,0))],
  [(true,(0,0),(3,0))],
  [(false,(0,0),(3,1))],
  [(true,(0,0),(3,1))],
  [(false,(0,0),(4,0))],
  [(true,(0,0),(4,0))],
  [(false,(-1,0),(0,0)),(false,(0,0),(1,0)),(true,(0,0),(0,1))],
  [(false,(0,0),(1,0)),(true,(0,0),(0,1)),(false,(-1,0),(0,0))],
  [(false,(-1,1),(0,1)),(false,(0,0),(1,0)),(true,(0,0),(0,1))],
  [(false,(0,0),(1,0)),(true,(0,0),(0,1)),(false,(-1,1),(0,1))],
  [(false,(0,-1),(0,0)),(false,(0,0),(1,0)),(true,(0,0),(0,1))],
  [(false,(0,0),(1,0)),(true,(0,0),(0,1)),(false,(0,-1),(0,0))],
  [(false,(0,0),(0,1)),(false,(0,0),(1,0)),(true,(0,0),(0,1))],
  [(false,(0,0),(1,0)),(true,(0,0),(0,1)),(false,(0,0),(0,1))],
  [(false,(0,0),(1,0)),(false,(0,0),(1,0)),(true,(0,0),(0,1))],
  [(false,(0,0),(1,0)),(true,(0,0),(0,1)),(false,(0,0),(1,0))],
  [(false,(0,1),(0,2)),(false,(0,0),(1,0)),(true,(0,0),(0,1))],
  [(false,(0,0),(1,0)),(true,(0,0),(0,1)),(false,(0,1),(0,2))],
  [(false,(0,1),(1,1)),(false,(0,0),(1,0)),(true,(0,0),(0,1))],
  [(false,(0,0),(1,0)),(true,(0,0),(0,1)),(false,(0,1),(1,1))],
  [(false,(1,-1),(1,0)),(false,(0,0),(1,0)),(true,(0,0),(0,1))],
  [(false,(0,0),(1,0)),(true,(0,0),(0,1)),(false,(1,-1),(1,0))],
  [(false,(1,0),(1,1)),(false,(0,0),(1,0)),(true,(0,0),(0,1))],
  [(false,(0,0),(1,0)),(true,(0,0),(0,1)),(false,(1,0),(1,1))],
  [(false,(1,0),(2,0)),(false,(0,0),(1,0)),(true,(0,0),(0,1))],
  [(false,(0,0),(1,0)),(true,(0,0),(0,1)),(false,(1,0),(2,0))],
  [(true,(-1,0),(0,0)),(false,(0,0),(1,0)),(true,(0,0),(0,1))],
  [(false,(0,0),(1,0)),(true,(0,0),(0,1)),(true,(-1,0),(0,0))],
  [(true,(-1,1),(0,1)),(false,(0,0),(1,0)),(true,(0,0),(0,1))],
  [(false,(0,0),(1,0)),(true,(0,0),(0,1)),(true,(-1,1),(0,1))],
  [(true,(0,-1),(0,0)),(false,(0,0),(1,0)),(true,(0,0),(0,1))],
  [(false,(0,0),(1,0)),(true,(0,0),(0,1)),(true,(0,-1),(0,0))],
  [(true,(0,0),(0,1)),(false,(0,0),(1,0)),(true,(0,0),(0,1))],
  [(false,(0,0),(1,0)),(true,(0,0),(0,1)),(true,(0,0),(0,1))],
  [(true,(0,0),(1,0)),(false,(0,0),(1,0)),(true,(0,0),(0,1))],
  [(false,(0,0),(1,0)),(true,(0,0),(0,1)),(true,(0,0),(1,0))],
  [(true,(0,1),(0,2)),(false,(0,0),(1,0)),(true,(0,0),(0,1))],
  [(false,(0,0),(1,0)),(true,(0,0),(0,1)),(true,(0,1),(0,2))],
  [(true,(0,1),(1,1)),(false,(0,0),(1,0)),(true,(0,0),(0,1))],
  [(false,(0,0),(1,0)),(true,(0,0),(0,1)),(true,(0,1),(1,1))],
  [(true,(1,-1),(1,0)),(false,(0,0),(1,0)),(true,(0,0),(0,1))],
  [(false,(0,0),(1,0)),(true,(0,0),(0,1)),(true,(1,-1),(1,0))],
  [(true,(1,0),(1,1)),(false,(0,0),(1,0)),(true,(0,0),(0,1))],
  [(false,(0,0),(1,0)),(true,(0,0),(0,1)),(true,(1,0),(1,1))],
  [(true,(1,0),(2,0)),(false,(0,0),(1,0)),(true,(0,0),(0,1))],
  [(false,(0,0),(1,0)),(true,(0,0),(0,1)),(true,(1,0),(2,0))],
  [(false,(-2,0),(-1,0)),(false,(0,0),(1,0)),(true,(0,0),(-1,0))],
  [(false,(0,0),(1,0)),(true,(0,0),(-1,0)),(false,(-2,0),(-1,0))],
  [(false,(-1,-1),(-1,0)),(false,(0,0),(1,0)),(true,(0,0),(-1,0))],
  [(false,(0,0),(1,0)),(true,(0,0),(-1,0)),(false,(-1,-1),(-1,0))],
  [(false,(-1,0),(-1,1)),(false,(0,0),(1,0)),(true,(0,0),(-1,0))],
  [(false,(0,0),(1,0)),(true,(0,0),(-1,0)),(false,(-1,0),(-1,1))],
  [(false,(-1,0),(0,0)),(false,(0,0),(1,0)),(true,(0,0),(-1,0))],
  [(false,(0,0),(1,0)),(true,(0,0),(-1,0)),(false,(-1,0),(0,0))],
  [(false,(0,-1),(0,0)),(false,(0,0),(1,0)),(true,(0,0),(-1,0))],
  [(false,(0,0),(1,0)),(true,(0,0),(-1,0)),(false,(0,-1),(0,0))],
  [(false,(0,0),(0,1)),(false,(0,0),(1,0)),(true,(0,0),(-1,0))],
  [(false,(0,0),(1,0)),(true,(0,0),(-1,0)),(false,(0,0),(0,1))],
  [(false,(0,0),(1,0)),(false,(0,0),(1,0)),(true,(0,0),(-1,0))],
  [(false,(0,0),(1,0)),(true,(0,0),(-1,0)),(false,(0,0),(1,0))],
  [(false,(1,-1),(1,0)),(false,(0,0),(1,0)),(true,(0,0),(-1,0))],
  [(false,(0,0),(1,0)),(true,(0,0),(-1,0)),(false,(1,-1),(1,0))],
  [(false,(1,0),(1,1)),(false,(0,0),(1,0)),(true,(0,0),(-1,0))],
  [(false,(0,0),(1,0)),(true,(0,0),(-1,0)),(false,(1,0),(1,1))],
  [(false,(1,0),(2,0)),(false,(0,0),(1,0)),(true,(0,0),(-1,0))],
  [(false,(0,0),(1,0)),(true,(0,0),(-1,0)),(false,(1,0),(2,0))],
  [(true,(-2,0),(-1,0)),(false,(0,0),(1,0)),(true,(0,0),(-1,0))],
  [(false,(0,0),(1,0)),(true,(0,0),(-1,0)),(true,(-2,0),(-1,0))],
  [(true,(-1,-1),(-1,0)),(false,(0,0),(1,0)),(true,(0,0),(-1,0))],
  [(false,(0,0),(1,0)),(true,(0,0),(-1,0)),(true,(-1,-1),(-1,0))],
  [(true,(-1,0),(-1,1)),(false,(0,0),(1,0)),(true,(0,0),(-1,0))],
  [(false,(0,0),(1,0)),(true,(0,0),(-1,0)),(true,(-1,0),(-1,1))],
  [(true,(-1,0),(0,0)),(false,(0,0),(1,0)),(true,(0,0),(-1,0))],
  [(false,(0,0),(1,0)),(true,(0,0),(-1,0)),(true,(-1,0),(0,0))],
  [(true,(0,-1),(0,0)),(false,(0,0),(1,0)),(true,(0,0),(-1,0))],
  [(false,(0,0),(1,0)),(true,(0,0),(-1,0)),(true,(0,-1),(0,0))],
  [(true,(0,0),(0,1)),(false,(0,0),(1,0)),(true,(0,0),(-1,0))],
  [(false,(0,0),(1,0)),(true,(0,0),(-1,0)),(true,(0,0),(0,1))],
  [(true,(0,0),(1,0)),(false,(0,0),(1,0)),(true,(0,0),(-1,0))],
  [(false,(0,0),(1,0)),(true,(0,0),(-1,0)),(true,(0,0),(1,0))],
  [(true,(1,-1),(1,0)),(false,(0,0),(1,0)),(true,(0,0),(-1,0))],
  [(false,(0,0),(1,0)),(true,(0,0),(-1,0)),(true,(1,-1),(1,0))],
  [(true,(1,0),(1,1)),(false,(0,0),(1,0)),(true,(0,0),(-1,0))],
  [(false,(0,0),(1,0)),(true,(0,0),(-1,0)),(true,(1,0),(1,1))],
  [(true,(1,0),(2,0)),(false,(0,0),(1,0)),(true,(0,0),(-1,0))],
  [(false,(0,0),(1,0)),(true,(0,0),(-1,0)),(true,(1,0),(2,0))],
  [(true,(0,0),(0,1)),(true,(0,2),(0,3))],
  [(false,(0,0),(0,1)),(true,(0,2),(0,3))],
  [(true,(0,0),(0,1)),(true,(0,2),(1,2))],
  [(true,(0,0),(0,1)),(false,(0,2),(1,2))],
  [(true,(0,0),(0,1)),(true,(0,3),(1,3))],
  [(true,(0,0),(0,1)),(false,(0,3),(1,3))],
  [(true,(0,0),(0,1)),(true,(1,0),(1,1))],
  [(false,(0,0),(0,1)),(true,(1,0),(1,1))],
  [(true,(0,0),(0,1)),(false,(1,0),(2,0))],
  [(true,(0,0),(0,1)),(true,(1,1),(1,2))],
  [(false,(0,0),(0,1)),(true,(1,1),(1,2))],
  [(false,(0,0),(0,1)),(true,(1,2),(1,3))],
  [(true,(0,0),(0,1)),(true,(1,2),(2,2))],
  [(false,(0,0),(0,1)),(true,(1,2),(2,2))],
  [(true,(0,0),(0,1)),(true,(2,0),(2,1))],
  [(false,(0,0),(0,1)),(true,(2,0),(2,1))],
  [(true,(0,0),(0,1)),(false,(2,0),(3,0))],
  [(true,(0,0),(0,1)),(true,(2,1),(2,2))],
  [(false,(0,0),(0,1)),(true,(2,1),(2,2))],
  [(false,(0,0),(0,1)),(false,(0,2),(0,3))],
  [(false,(0,0),(0,1)),(false,(0,2),(1,2))],
  [(false,(0,0),(0,1)),(false,(0,3),(1,3))],
  [(false,(0,0),(0,1)),(false,(1,0),(1,1))],
  [(false,(0,0),(0,1)),(false,(1,1),(1,2))],
  [(false,(0,0),(0,1)),(false,(1,2),(2,2))],
  [(false,(0,0),(0,1)),(false,(2,0),(2,1))],
  [(false,(0,0),(0,1)),(false,(2,1),(2,2))],
  [(false,(0,0),(0,1)),(false,(0,0),(0,2))],
  [(false,(0,0),(0,1)),(false,(0,0),(1,0))]]

def bank (i : ℕ) : Chain Cell := entries[i]?.getD []

def seen (ω : State) := observe ω bank

def bent : Fin 10 ↪ Cell where
  toFun i := if i.val = 0 then (0,0) else
    if i.val = 1 then (1,0) else
    if i.val = 2 then (0,1) else
    if i.val = 3 then (-1,0) else
    if i.val = 4 then (-1,1) else
    if i.val = 5 then (0,-1) else
    if i.val = 6 then (0,2) else
    if i.val = 7 then (1,-1) else
    if i.val = 8 then (1,1) else
    (2,0)
  inj' := by
    intro x y
    fin_cases x <;> fin_cases y <;> decide +kernel

def bentEdges : List (Fin 10 × Fin 10) := [(3,0),(4,2),(5,0),(0,2),(0,1),(2,6),(2,8),(7,1),(1,8),(1,9)]
def bentWord : Chain (Fin 10) := [(false,0,1),(true,0,2)]
def bentT : Ledger.Row := [(18,1),(19,-1),(20,1),(21,-1),(22,1),(23,-1),(24,1),(25,-1),(26,1),(27,-1),(28,1),(29,-1),(30,1),(31,-1),(32,1),(33,-1),(34,1),(35,-1),(36,1),(37,-1)]
def bentP : Ledger.Row := [(38,1),(39,-1),(40,1),(41,-1),(42,1),(43,-1),(44,1),(45,-1),(46,1),(47,-1),(48,1),(49,-1),(50,1),(51,-1),(52,1),(53,-1),(54,1),(55,-1),(56,1),(57,-1)]

theorem bent_rule {J : ℝ} {ω : State} (hm : Minimizes J 1 ω)
    (ht : 0 ≤ 1+2*J) (hu : 0 ≤ -J) :
    J * Ledger.value (seen ω) bentT - (1+J) * Ledger.value (seen ω) bentP = 0 := by
  refine rule (p:=bent) (es:=bentEdges) (w:=bentWord) (S:=fun i => i.val < 3) hm ht hu ?_ ?_ ?_ bank ?_ ?_
  · constructor <;> decide +kernel
  · decide +kernel
  · unfold within
    decide +kernel
  · decide +kernel
  · decide +kernel

def line : Fin 11 ↪ Cell where
  toFun i := if i.val = 0 then (0,0) else
    if i.val = 1 then (1,0) else
    if i.val = 2 then (-1,0) else
    if i.val = 3 then (-2,0) else
    if i.val = 4 then (-1,-1) else
    if i.val = 5 then (-1,1) else
    if i.val = 6 then (0,-1) else
    if i.val = 7 then (0,1) else
    if i.val = 8 then (1,-1) else
    if i.val = 9 then (1,1) else
    (2,0)
  inj' := by
    intro x y
    fin_cases x <;> fin_cases y <;> decide +kernel

def lineEdges : List (Fin 11 × Fin 11) := [(3,2),(4,2),(2,5),(2,0),(6,0),(0,7),(0,1),(8,1),(1,9),(1,10)]
def lineWord : Chain (Fin 11) := [(false,0,1),(true,0,2)]
def lineT : Ledger.Row := [(58,1),(59,-1),(60,1),(61,-1),(62,1),(63,-1),(64,1),(65,-1),(66,1),(67,-1),(68,1),(69,-1),(70,1),(71,-1),(72,1),(73,-1),(74,1),(75,-1),(76,1),(77,-1)]
def lineP : Ledger.Row := [(78,1),(79,-1),(80,1),(81,-1),(82,1),(83,-1),(84,1),(85,-1),(86,1),(87,-1),(88,1),(89,-1),(90,1),(91,-1),(92,1),(93,-1),(94,1),(95,-1),(96,1),(97,-1)]

theorem line_rule {J : ℝ} {ω : State} (hm : Minimizes J 1 ω)
    (ht : 0 ≤ 1+2*J) (hu : 0 ≤ -J) :
    J * Ledger.value (seen ω) lineT - (1+J) * Ledger.value (seen ω) lineP = 0 := by
  refine rule (p:=line) (es:=lineEdges) (w:=lineWord) (S:=fun i => i.val < 3) hm ht hu ?_ ?_ ?_ bank ?_ ?_
  · constructor <;> decide +kernel
  · decide +kernel
  · unfold within
    decide +kernel
  · decide +kernel
  · decide +kernel

end Stencil.Square
end Nematic
