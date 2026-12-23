module

public import Nematic.Prices

/-!
# Folding the symmetry orbits in the finite moment calculation
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace Nematic


namespace Spectral
open Ledger

theorem numerator_swap (a b d n : ℕ) : numerator a b d n = numerator b a d n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [numerator,numerator,ih]; ring

def smallOffset (i : ℕ) : Bool :=
  min ((pos i).1 + (pos i).2).natAbs ((pos i).1 - (pos i).2).natAbs < 32

def address (i : ℕ) : ℕ :=
  let a := ((pos i).1 + (pos i).2).natAbs
  let b := ((pos i).1 - (pos i).2).natAbs
  32 * max a b + min a b

def foldRow (p : Row) : Row := p.map fun z => (address z.1,z.2)

def fee (n d j : ℕ) : ℕ := 4^(4-d) * numerator (j/32) (j%32) d n

theorem fee_eq (n d i : ℕ) (h : smallOffset i = true) :
    fee n d (address i) = fourierNum n d (pos i) := by
  simp only [smallOffset,decide_eq_true_eq] at h
  unfold fee address fourierNum
  dsimp only
  rw [Nat.mul_add_div (by decide : 0 < 32),Nat.div_eq_of_lt h,add_zero,
    Nat.mul_add_mod,Nat.mod_eq_of_lt h]
  rcases le_total ((pos i).1 + (pos i).2).natAbs ((pos i).1 - (pos i).2).natAbs with he|he
  · rw [max_eq_right he,min_eq_left he,numerator_swap]
  · rw [max_eq_left he,min_eq_right he]

def folded (n d : ℕ) (s : Row) : ℤ := (s.map fun z => z.2*(fee n d z.1:ℤ)).sum

theorem folded_append (n d : ℕ) (s t : Row) :
    folded n d (s ++ t) = folded n d s + folded n d t := by simp [folded]

theorem row_eq (n d : ℕ) (p : Row) (h : p.all (fun z => smallOffset z.1) = true) :
    sumNum n d p = folded n d (foldRow p) := by
  simp only [sumNum,folded,foldRow,List.map_map,Function.comp_def]
  have hh := List.all_eq_true.mp h
  exact congrArg List.sum (List.map_congr_left fun z hz => by rw [fee_eq _ _ _ (hh z hz)])

structure Grouping (b : ℤ) (p r : Row) : Prop where
  valid : p.all (fun z => smallOffset z.1) = true
  capacity : Ledger.size (foldRow p) + Ledger.size r < b
  packed : code b (foldRow p) = code b r

theorem Grouping.sum {b : ℤ} {p r : Row} (h : Grouping b p r) (n d : ℕ) :
    sumNum n d p = folded n d r := by
  rw [row_eq _ _ _ h.valid]
  have he := Ledger.congr h.capacity h.packed (fun j => (fee n d j:ℝ))
  apply Int.cast_injective (α:=ℝ)
  simpa only [Ledger.value,folded,Int.cast_list_sum,List.map_map,Function.comp_def,Int.cast_mul,
    Int.cast_natCast] using he

end Spectral
end Nematic
