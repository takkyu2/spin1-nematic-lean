module

public import Nematic.EndPoints
public import Nematic.Marginals

/-!
# Common integral numerators for the input to the gate layer
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace Nematic


namespace Strip

abbrev IntPair := Ind → Ind → ℤ

structure Sheet where
  site : C → Ind → ℤ
  vert : C → IntPair
  hor : C → IntPair

def Sheet.rat (P : Sheet) (d : ℤ) : Marginals where
  site j a := (P.site j a:ℂ)/d
  vert j a b := (P.vert j a b:ℂ)/d
  hor j a b := (P.hor j a b:ℂ)/d

variable {D : Type} [Fintype D]

namespace Input
variable (A : Input D)

def base := A.M*A.N*A.N

def lOne (j : C) (x : Ind) (b d : D) :=
  localOne (fun s t => A.incoming s t b d) j x

def rOne (j : C) (x : Ind) (a c : D) :=
  localOne (fun s t => A.outgoing s t a c) j x

def vPair (j : C) (x y : Ind) (b : D) :=
  localPair (fun s t => A.incoming s t b b) j 1 x y

def sheet : Sheet where
  site j x := (∑ b, A.lOne j x b b) * A.N
  vert j x y := (∑ b, A.vPair j x y b) * A.N
  hor j x y := ∑ b, ∑ d, A.lOne j x b d * A.rOne j y b d

variable {A}
namespace Exact
variable (h : A.Exact)

include h in
theorem base_pos : 0 < A.base := mul_pos (mul_pos h.mass h.scale) h.scale

theorem single (j : C) (x : Ind) :
    h.source.single [(j,x)] = (A.sheet.site j x:ℂ) / A.base := by
  simp only [h.oneColumn,L,evalOne,sheet,lOne,base,← Finset.sum_div,Int.cast_mul,Int.cast_sum]
  rw [mul_div_mul_right _ _ (show (A.N:ℂ) ≠ 0 by exact_mod_cast h.scale.ne')]

theorem pair (j : C) (x y : Ind) :
    h.source.single [(j,x),(1,y)] = (A.sheet.vert j x y:ℂ) / A.base := by
  simp only [h.oneColumn,L,evalPair,sheet,vPair,base,← Finset.sum_div,Int.cast_mul,Int.cast_sum]
  rw [mul_div_mul_right _ _ (show (A.N:ℂ) ≠ 0 by exact_mod_cast h.scale.ne')]

theorem neighboring (j : C) (x y : Ind) :
    h.source.double [(j,x)] [(j,y)] = (A.sheet.hor j x y:ℂ) / A.base := by
  simp only [h.twoColumns,L,Rt,evalOne,sheet,lOne,rOne,base,div_mul_div_comm,← Finset.sum_div,
    Int.cast_mul,Int.cast_sum]

theorem data_eq : h.source.data = A.sheet.rat A.base := by
  unfold Source.data Sheet.rat
  congr 1
  · exact funext fun j => funext (h.single j)
  · exact funext fun j => funext fun x => funext (h.pair j x)
  · exact funext fun j => funext fun x => funext (h.neighboring j x)

end Exact
end Input
end Strip
end Nematic
