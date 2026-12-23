module

public import Nematic.Tables

/-!
# Reducing a sparse two-site gate to integer sums
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace Nematic


namespace Strip.Check

variable (G : Coupler) (B : ℤ) (P : Sheet)

def guardMul (u v : ℤ) : ℤ := if u = 0 then 0 else u * v

theorem guardMul_eq (u v : ℤ) : guardMul u v = u * v := by
  unfold guardMul
  split <;> simp_all

def half (j : Bool) (s a b : Ind) :=
  spin.total fun i => if j then G.pair (i,i) s a b else G.pair s (i,i) a b

def front (s t : Ind) :=
  ind.total fun a => ind.total fun b =>
    guardMul (G.pair s t a b) (P.site 0 a * P.site 2 b) +
    guardMul (half G false s a b) (P.vert 0 a t * P.site 2 b) +
    guardMul (half G true s a b) (P.site 0 a * P.vert 2 b t)

def side (j : Bool) (s t : Ind) :=
  ind.total fun a => ind.total fun b =>
    guardMul (half G j s a b) <|
      ind.total fun c => ind.total fun d =>
        guardMul (half G j t c d) (P.hor 0 a c * P.hor 2 b d)

def total (s t : Ind) :=
  G.sq * front G P s t + side G P false s t + side G P true s t + G.sq*G.sq*B*P.hor 1 s t

theorem total_spec (s t : Ind) : P.totalNum G B s t = total G B P s t := by
  simp only [Sheet.totalNum,Sheet.across,Sheet.first,Sheet.last,Sheet.along,
    total,front,side,show half G = G.half by funext j s x y; simp only [half,spin.spec,Coupler.half],ind.spec,guardMul_eq,Finset.sum_add_distrib,Finset.mul_sum,
    mul_assoc]

def subtotal (f : Bool) :=
  ind.total fun s => total G B P s (if f then s.swap else s)

theorem sum_spec (f : Bool) : sheetSum G B P f = subtotal G B P f := by
  simp only [sheetSum,total_spec,subtotal,ind.spec,Fintype.sum_prod_type,Prod.swap_prod_mk]

theorem checkGate (hg : 0 < G.g)
    (h : ∀ i j k l : C, spin.total (fun a => spin.total
      (fun b => G.u a b i j * G.u a b k l)) = if i=k ∧ j=l then G.g^2 else 0) : G.Sound := by
  simp only [spin.spec] at h
  exact ⟨hg,h⟩

theorem checkSums (t p q x y : ℤ)
    (ht : subtotal G B P true = t) (hp : subtotal G B P false = p)
    (hx : 12*x*Sheet.denominator G B ≤ q*(t+p-4*Sheet.denominator G B))
    (hy : 12*y*Sheet.denominator G B ≤ q*(p-t)) : TrialCheck G B P q x y := by
  simp only [TrialCheck,sum_spec,ht,hp]
  exact ⟨hx,hy⟩

end Strip.Check
end Nematic
