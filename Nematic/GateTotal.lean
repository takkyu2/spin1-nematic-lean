module

public import Nematic.Coupler
public import Nematic.Restrict

/-!
# An integer numerator for the six two-site correlations
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace Nematic


namespace Strip
namespace Sheet
variable (P : Sheet) (G : Coupler) (B : ℤ)

def across (s t : Ind) : ℤ := ∑ a, ∑ b,
  G.pair s t a b * (P.site 0 a * P.site 2 b)

def first (s t : Ind) : ℤ := ∑ a, ∑ b,
  G.half false s a b * (P.vert 0 a t * P.site 2 b)

def last (s t : Ind) : ℤ := ∑ a, ∑ b,
  G.half true s a b * (P.site 0 a * P.vert 2 b t)

def along (j : Bool) (s t : Ind) : ℤ := ∑ a, ∑ b, ∑ c, ∑ d,
  G.half j s a b * G.half j t c d * (P.hor 0 a c * P.hor 2 b d)

def totalNum (s t : Ind) : ℤ :=
  G.sq * (P.across G s t + P.first G s t + P.last G s t) +
  P.along G false s t + P.along G true s t + G.sq*G.sq*B*P.hor 1 s t

def denominator (G : Coupler) (B : ℤ) := G.sq*G.sq*(B*B)

theorem across_eq (s t : Ind) : (P.rat B).across G.op s t =
    (P.across G s t : ℂ) / (G.sq*(B*B):ℂ) := by
  simp only [Marginals.across,G.pull_entry,rat,across,Int.cast_sum,Int.cast_mul,
    div_mul_div_comm,Finset.sum_div]

theorem first_eq (s t : Ind) : (P.rat B).first G.op s t =
    (P.first G s t : ℂ) / (G.sq*(B*B):ℂ) := by
  simp only [Marginals.first,G.pull_half,rat,first,Int.cast_sum,Int.cast_mul,
    div_mul_div_comm,Finset.sum_div]

theorem last_eq (s t : Ind) : (P.rat B).last G.op s t =
    (P.last G s t : ℂ) / (G.sq*(B*B):ℂ) := by
  simp only [Marginals.last,G.pull_half,rat,last,Int.cast_sum,Int.cast_mul,
    div_mul_div_comm,Finset.sum_div]

theorem along_eq (j : Bool) (s t : Ind) : (P.rat B).along G.op j s t =
    (P.along G j s t : ℂ) / (denominator G B : ℂ) := by
  simp only [Marginals.along,G.pull_half,rat,along,Int.cast_sum,Int.cast_mul,denominator,
    div_mul_div_comm,Finset.sum_div]

end Sheet

def Marginals.combined (P : Marginals) (U : Op Bool) (s t : Ind) :=
  P.first U s t + P.along U false s t + P.last U s t + P.hor 1 s t +
    P.across U s t + P.along U true s t

def sheetSum (G : Coupler) (B : ℤ) (P : Sheet) (flip : Bool) :=
  ∑ a : C, ∑ b : C, P.totalNum G B (a,b) (if flip then (b,a) else (a,b))

variable {G : Coupler} {B : ℤ} (P : Sheet)

theorem gate_sq_pos (hg : G.Sound) : 0 < G.sq := mul_pos hg.1 hg.1

theorem denom_pos (hg : G.Sound) (hb : 0 < B) : 0 < Sheet.denominator G B :=
  mul_pos (mul_pos (gate_sq_pos hg) (gate_sq_pos hg)) (mul_pos hb hb)

theorem combined_eq (hg : G.Sound) (hb : 0 < B) (s t : Ind) :
    (P.rat B).combined G.op s t =
      (P.totalNum G B s t:ℂ) / (Sheet.denominator G B:ℂ) := by
  have hp : (G.sq:ℂ) ≠ 0 := by exact_mod_cast (gate_sq_pos hg).ne'
  have hq : (B:ℂ) ≠ 0 := by exact_mod_cast hb.ne'
  rw [Marginals.combined,P.first_eq,P.last_eq,P.across_eq,P.along_eq,P.along_eq]
  simp only [Sheet.rat,Sheet.totalNum,Sheet.denominator,Int.cast_add,Int.cast_mul]
  field_simp
  ring

theorem pair_total (hg : G.Sound) (hb : 0 < B) (f : Bool) :
    (∑ a : C, ∑ b : C, ((P.rat B).combined G.op (a,b)
      (if f then (b,a) else (a,b))).re) =
      (sheetSum G B P f:ℝ) / (Sheet.denominator G B:ℝ) := by
  have he (x y : ℤ) : ((x:ℂ)/y).re = (x:ℝ)/y := by
    simp
  simp only [sheetSum,combined_eq P hg hb,he,Int.cast_sum,Finset.sum_div]

end Strip
end Nematic
