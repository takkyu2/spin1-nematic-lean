module

public import Nematic.PointGroup

/-!
# Products of exchanges and pair projectors in the local algebra
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace Nematic


namespace Stencil

abbrev Link (X : Type) := Bool × X × X
abbrev Chain (X : Type) := List (Link X)

variable {X Y Z : Type}

def onSite (f : X → Y) (p : Link X) : Link Y := (p.1,f p.2.1,f p.2.2)
def rename (f : X → Y) (w : Chain X) := w.map (onSite f)

theorem rename_comp (g : Y → Z) (f : X → Y) (w : Chain X) :
    rename g (rename f w) = rename (g ∘ f) w := by simp [rename,onSite,Function.comp_def]

def second (b : Bool) (a c : C) : Ind := if b then (a,c) else (c,a)

def read (m : Table X) : Chain X → ℂ
  | [] => m []
  | (b,x,y)::w => ∑ a, ∑ c, read (fun v => m ((x,(a,c))::(y,second b a c)::v)) w

theorem read_map (f : X → Y) (m : Table Y) (w : Chain X) :
    read m (rename f w) = read (fun v => m (relabel f v)) w := by
  induction w generalizing m with
  | nil => rfl
  | cons z w ih =>
    rcases z with ⟨b,x,y⟩
    change read m ((b,f x,f y)::rename f w) = _
    rw [read,read]
    simp only [ih]
    rfl

theorem read_pair (m : Table X) (x y : X) :
    (read m [(false,x,y)]).re = transMean m x y ∧
    (read m [(true,x,y)]).re = repaintMean m x y := by
  simp [read,second,transMean,repaintMean,Complex.re_sum]

def rigid (t a b : Bool) (z : Cell) (u : Cell) := z + PointGroup.move t a b u

theorem rigid_read {ω : State} (ht : TI ω) (hs : PointGroup.Symmetric ω) (w : Chain Cell)
    (t a b : Bool) (z : Cell) : read ω (rename (rigid t a b z) w) = read ω w := by
  rw [read_map]
  congr 1
  funext v
  unfold rigid
  rw [show (fun u => z + PointGroup.move t a b u) =
    (fun u => z+u) ∘ PointGroup.move t a b from rfl,← relabel_comp]
  rw [ht.2]
  exact congrFun (hs.act t a b) v

variable [Fintype X] {m : Table X}

def edge (p : Link X) : Op X :=
  if p.1 then pairOp p.2.1 p.2.2 else swapOp p.2.1 p.2.2

def op (w : Chain X) : Op X := (w.map edge).prod

theorem op_cons (e : Link X) (w : Chain X) : op (e::w) = edge e * op w := by simp [op]

theorem op_append (w v : Chain X) : op (w++v) = op w * op v := by simp [op]

theorem edge_units (b : Bool) (x y : X) : edge (b,x,y) =
    ∑ a, ∑ c, unitOp x (a,c) * unitOp y (second b a c) := by
  cases b <;> rfl

theorem read_op (h : Rep m) (w : Chain X) : moment m (op w) = read m w := by
  suffices ∀ v : Word X, moment m (wordOp v * op w) = read (fun u => m (v++u)) w by
    simpa using this []
  induction w with
  | nil => intro v; simpa [op,read] using h.word v
  | cons p w ih =>
    rcases p with ⟨b,x,y⟩
    intro v
    rw [op_cons,edge_units,read]
    simp only [Finset.sum_mul,Finset.mul_sum,moment_sum]
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun c _ => ?_
    simpa [wordOp_append,mul_assoc] using ih (v ++ [(x,(a,c)),(y,second b a c)])

theorem local_read {ω : State} (h : TI ω) (p : X ↪ Cell) (w : Chain X) :
    moment (pull p ω) (op w) = read ω (rename p w) := by
  rw [read_op (h.1.rep p),read_map]
  rfl

end Stencil
end Nematic
