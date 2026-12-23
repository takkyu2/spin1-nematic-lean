module

public import Nematic.FilterBound
public import Nematic.Vocabulary

/-!
# Reducing the square-symmetric Fourier test to eight nonzero displacements
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace Nematic


namespace Stencil.Square
open Spectral Spectral.Example Ledger PointGroup

def coord (i : ℕ) : Cell := ((i/32:ℕ),(i%32:ℕ))

def representative (x : Cell) : ℕ :=
  32 * max x.1.natAbs x.2.natAbs + min x.1.natAbs x.2.natAbs

def reduced (p : Row) : Row := p.map (fun z => (representative (pos z.1),z.2))

def nine : Row := [
  (0,60712269030000000),
  (32,197725289710000000),
  (33,173114700460000000),
  (64,124315903250000000),
  (65,213369355510000000),
  (66,66361865870000000),
  (96,57427368160000000),
  (97,92676649500000000),
  (128,14296598510000000)]

def weighted (ω : State) : ℝ :=
  (6071226903*(1/3) +
    19772528971*qCorr ω 0 (1,0) +
    17311470046*qCorr ω 0 (1,1) +
    12431590325*qCorr ω 0 (2,0) +
    21336935551*qCorr ω 0 (2,1) +
    6636186587*qCorr ω 0 (2,2) +
    5742736816*qCorr ω 0 (3,0) +
    9267664950*qCorr ω 0 (3,1) +
    1429659851*qCorr ω 0 (4,0)) / 100000000000

variable {ω : State}

theorem canon (hs : Symmetric ω) (x : Cell) (h : min x.1.natAbs x.2.natAbs < 32) :
    qCorr ω 0 (coord (representative x)) = qCorr ω 0 x := by
  have he (t a b : Bool) : qCorr ω 0 (PointGroup.move t a b x) = qCorr ω 0 x := by
    have hh : PointGroup.move t a b 0 = 0 := by cases t <;> simp [PointGroup.move]
    have hv : qCorr (reflect (PointGroup.move t a b) ω) 0 x =
        qCorr ω (PointGroup.move t a b 0) (PointGroup.move t a b x) := rfl
    rw [hh,hs.act] at hv
    exact hv.symm
  have habs (u : ℤ) : (u.natAbs : ℤ) = if decide (u<0) then -u else u := by
    rw [Int.natCast_natAbs]
    simp only [decide_eq_true_eq]
    split
    · exact abs_of_neg ‹_›
    · exact abs_of_nonneg (by omega)
  rw [coord,representative,Nat.mul_add_div (by decide : 0 < 32),Nat.div_eq_of_lt h,add_zero,
    Nat.mul_add_mod,Nat.mod_eq_of_lt h]
  rcases le_total x.1.natAbs x.2.natAbs with h|h
  · rw [max_eq_right h,min_eq_left h,habs,habs]
    exact he true _ _
  · rw [max_eq_left h,min_eq_right h,habs,habs]
    exact he false _ _

theorem grouped : Ledger.size (reduced Example.window) + Ledger.size nine < radix ∧
    Ledger.code radix (reduced Example.window) = Ledger.code radix nine := by decide +kernel

theorem limits : Example.window.all (fun z =>
    decide (min (pos z.1).1.natAbs (pos z.1).2.natAbs < 32)) = true := by decide +kernel

theorem value_nine (h : TI ω) :
    ((scale:ℝ)⁻¹ * value (fun i => qCorr ω 0 (coord i)) nine) = weighted ω := by
  have hd : qCorr ω 0 (0,0) = 1/3 := qCorr_diag h.1 0
  have h0 : coord 0 = (0,0) := by decide +kernel
  have h1 : coord 32 = (1,0) := by decide +kernel
  have h2 : coord 33 = (1,1) := by decide +kernel
  have h3 : coord 64 = (2,0) := by decide +kernel
  have h4 : coord 65 = (2,1) := by decide +kernel
  have h5 : coord 66 = (2,2) := by decide +kernel
  have h6 : coord 96 = (3,0) := by decide +kernel
  have h7 : coord 97 = (3,1) := by decide +kernel
  have h8 : coord 128 = (4,0) := by decide +kernel
  simp only [nine,value_cons,h0,h1,h2,h3,h4,h5,h6,h7,h8,hd,weighted,scale,
    show ∀ f, value f [] = 0 from fun _ => rfl]
  push_cast
  ring

theorem window_eval (h : TI ω) (hs : Symmetric ω) {S : Functional}
    (hS : Spectrum (qCorr ω 0) S) : S W = weighted ω := by
  rw [W,filterPoly,map_smul,smul_eq_mul,series_functional,← value_nine h,
    ← Ledger.congr grouped.1 grouped.2]
  congr 1
  simp only [value,reduced,List.map_map,Function.comp_def]
  refine congrArg List.sum (List.map_congr_left fun z hz => ?_)
  rw [hS.coeff,canon hs _ (of_decide_eq_true (List.all_eq_true.mp limits z hz))]

end Stencil.Square
end Nematic
