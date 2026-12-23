module

public import Nematic.Eight
public import Nematic.Witness

/-!
# Cleared coefficients of the local test and its variation in the coupling
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace Nematic


namespace Stencil.Square
open Ledger

def multiple (z : ℤ) (r : Row) : Row := r.map (fun u => (u.1,z*u.2))

theorem value_multiple (f : ℕ → ℝ) (x : ℤ) (r : Row) :
    value f (multiple x r) = x * value f r := by
  induction r with
  | nil => simp [multiple,value]
  | cons z r ih =>
    have he : multiple x (z::r) = (z.1,x*z.2)::multiple x r := rfl
    rw [he,value_cons,value_cons,ih,Int.cast_mul]
    ring

def principal : Row := [(2,-20436267880340),(3,-25870265382340),(4,1038688202760),(5,1038688202760),(6,745895419500),(7,745895419500),(8,1280216133060),(9,1280216133060),(10,398171195220),(11,398171195220),(12,344564208960),(13,344564208960),(14,556059897000),(15,556059897000),(16,85779591060),(17,85779591060)]

def correction : Row := [(2,-52068713400000),(3,-1468451400000)]

def mainRow : Row := principal ++
  multiple 179419117460 bentT ++ multiple 187116362540 bentP ++
  multiple 154796523420 lineT ++ multiple 161437436580 lineP

def changeRow : Row := correction ++
  multiple 183267740000 bentT ++ multiple (-183267740000) bentP ++
  multiple 158116980000 lineT ++ multiple (-158116980000) lineP

def scale : ℤ := 60000000000000
def c0 : ℝ := 757802293421301/1000000000000000
def c1 : ℝ := 13121619669521/15000000000000

def slack (η q d : ℝ) :=
  5*q + 3*η*d - (7594835284/10000000000 + η*(1754673210/10000000000))

def mixValue (f : ℕ → ℝ) (s : ℝ) :=
  c0 + value f mainRow / ↑scale + s*(c1 + value f changeRow / ↑scale)

variable {ω : State} {J : ℝ}

theorem simplify_rows (hm : Minimizes J 1 ω) (ht : 0 ≤ 1+2*J) (hu : 0 ≤ -J)
    (s : ℝ) (he : s = 21/1000-(1+2*J)) :
    mixValue (seen ω) s =
    c0 + value (seen ω) principal / ↑scale + s*(c1 + value (seen ω) correction / ↑scale) := by
  subst s
  simp only [mixValue,mainRow,changeRow,value_append,value_multiple,scale]
  push_cast
  linear_combination
    -9163387/1500000000 * bent_rule hm ht hu + -7905849/1500000000 * line_rule hm ht hu

theorem at_pair (h : TI ω) (i : ℕ) (x : Cell)
    (ht : bank i = [(false,0,x)]) (hp : bank (i+1) = [(true,0,x)]) :
    qCorr ω 0 x = (seen ω i + seen ω (i+1))/10 - 1/15 ∧
    dCorr ω 0 x = (seen ω (i+1) - seen ω i)/6 := by
  unfold seen observe
  rw [ht,hp,(read_pair ω 0 x).1,(read_pair ω 0 x).2,qCorr_local h.1]
  exact ⟨rfl,rfl⟩

theorem charged (h : TI ω) :
    weighted ω =
    (6071226903*(1/3) +
    19772528971*((seen ω 2 + seen ω 3)/10-1/15) +
    17311470046*((seen ω 4 + seen ω 5)/10-1/15) +
    12431590325*((seen ω 6 + seen ω 7)/10-1/15) +
    21336935551*((seen ω 8 + seen ω 9)/10-1/15) +
    6636186587*((seen ω 10 + seen ω 11)/10-1/15) +
    5742736816*((seen ω 12 + seen ω 13)/10-1/15) +
    9267664950*((seen ω 14 + seen ω 15)/10-1/15) +
    1429659851*((seen ω 16 + seen ω 17)/10-1/15)) / 100000000000 := by
  unfold weighted
  rw [(at_pair h 2 (1,0) (by decide +kernel) (by decide +kernel)).1,
    (at_pair h 4 (1,1) (by decide +kernel) (by decide +kernel)).1,
    (at_pair h 6 (2,0) (by decide +kernel) (by decide +kernel)).1,
    (at_pair h 8 (2,1) (by decide +kernel) (by decide +kernel)).1,
    (at_pair h 10 (2,2) (by decide +kernel) (by decide +kernel)).1,
    (at_pair h 12 (3,0) (by decide +kernel) (by decide +kernel)).1,
    (at_pair h 14 (3,1) (by decide +kernel) (by decide +kernel)).1,
    (at_pair h 16 (4,0) (by decide +kernel) (by decide +kernel)).1]

theorem c_equal (h : TI ω) :
    cBond ω false = (seen ω 2 + seen ω 3)/10 - 1/15 ∧
    dBond ω false = (seen ω 3 - seen ω 2)/6 :=
  at_pair h 2 (1,0) (by decide +kernel) (by decide +kernel)

end Stencil.Square
end Nematic
