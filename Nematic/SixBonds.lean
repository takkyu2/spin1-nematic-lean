module

public import Nematic.Marginals

/-!
# The six oriented gains of a three-row period
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace Nematic


namespace Strip

def payoff (J K : ℝ) (f : Pair) : ℝ := K + ∑ a : C, ∑ b : C,
  (-J * (f (a,b) (b,a)).re + (K+J) * (f (a,b) (a,b)).re)

def Marginals.unitGain (P : Marginals) (U : Op Bool) (J K : ℝ) (j : C) (a : Bool) : ℝ :=
  payoff J K (if a then
      if j=0 then P.first U else if j=1 then P.last U else P.across U
    else
      if j=0 then P.along U false else if j=1 then P.hor 1 else P.along U true)

def Marginals.total (P : Marginals) (U : Op Bool) (J K : ℝ) :=
  ∑ j, ∑ a, P.unitGain U J K j a

variable {D X : Type} [Fintype D] [Fintype X]
  {S : Source D} {m : Table X} {p : ℕ → ℕ → C → X} {U : Op Bool} {V : Op X}
  {n r i y : ℕ}

theorem from_pair {x y : X} (J K : ℝ) {f : Pair} (hm : m ∈ ensembles X)
    (he : ∀ a b, m [(x,a),(y,b)] = f a b) : gain J K m x y = payoff J K f := by
  simp only [gain,payoff,ensemble_empty hm,Complex.one_re,mul_one,he]

def phase (y : ℕ) : C := ⟨y%3,Nat.mod_lt _ (by decide)⟩
def position (p : ℕ → ℕ → C → X) (i y : ℕ) := p (y/3+1) i (phase y)

namespace Joined
variable {h : Stack S n m p} (g : Joined h U V)
include g

theorem horizontal (J K : ℝ) (hr : r+1 < n) (hi : i < n) (a : C) :
    gain J K (post m V) (p (r+1) i a) (p (r+1) (i+1) a) =
      S.data.unitGain U J K a false := by
  fin_cases a
  · exact from_pair J K g.valid (g.along (r:=r) (by omega) hi false)
  · exact from_pair J K g.valid (g.middle hr.le hi)
  · exact from_pair J K g.valid (g.along hr hi true)

theorem vertical (J K : ℝ) (hy : y/3+1 < n) (hi : i ≤ n) :
    gain J K (post m V) (position p i y) (position p i (y+1)) =
      S.data.unitGain U J K (phase y) true := by
  unfold position
  have hp : phase y = 0 ∨ phase y = 1 ∨ phase y = 2 := (by decide : ∀ a : C, a=0 ∨ a=1 ∨ a=2) _
  rcases hp with hz|hz|hz
  · have ht : y%3 = 0 := congrArg Fin.val hz
    rw [hz,show (y+1)/3=y/3 by omega,show phase (y+1)=1 by
      apply Fin.ext; change (y+1)%3=1; omega]
    exact from_pair J K g.valid (g.first (r:=y/3) (by omega) hi)
  · have ht : y%3 = 1 := congrArg Fin.val hz
    rw [hz,show (y+1)/3=y/3 by omega,show phase (y+1)=2 by
      apply Fin.ext; change (y+1)%3=2; omega]
    have hn := h.neq hy.le hy.le hi hi (a:=1) (b:=2) (.inr (.inr (by decide)))
    rw [(show Rep (post m V) from ensemble_family g.valid).gain_symm _ _ hn]
    exact from_pair J K g.valid (g.last hy hi)
  · have ht : y%3 = 2 := congrArg Fin.val hz
    rw [hz,show (y+1)/3=y/3+1 by omega,show phase (y+1)=0 by
      apply Fin.ext; change (y+1)%3=0; omega]
    have hn := h.neq hy.le hy hi hi (a:=2) (b:=0) (.inr (.inr (by decide)))
    rw [(show Rep (post m V) from ensemble_family g.valid).gain_symm _ _ hn]
    exact from_pair J K g.valid (g.across hy hi)

theorem localGain (J K : ℝ) (hy : y/3+1 < n) (hi : i < n) (a : Bool) :
    gain J K (post m V) (position p i y)
      (if a then position p i (y+1) else position p (i+1) y) =
      S.data.unitGain U J K (phase y) a := by
  cases a
  · exact g.horizontal J K hy hi _
  · exact g.vertical J K hy hi.le

end Joined
end Strip
end Nematic
