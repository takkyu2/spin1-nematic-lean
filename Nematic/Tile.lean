module

public import Nematic.Responses
public import Nematic.Amplitudes

/-!
# Exact four-site row tables for sums of spin words
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace Nematic


namespace Tile
open Angular Stencil Digits Matrix Ledger

abbrev Four := Fin 4

structure Term where
  coeff : ℤ
  w : Chain Four
  tag : ℕ
  turn : Bool
  flipX : Bool
  flipY : Bool
  offset : Cell

def term (t : Term) : Op Four := (t.coeff:ℂ) • (word t.w + (word t.w)ᴴ)

def output (t : Term) (s : ℕ) : Row :=
  Ledger.charge t.coeff (paths t.w s ++ paths t.w.reverse s)

theorem reverse_valid {X : Type} {w : Chain X} (h : Valid w) : Valid w.reverse := by
  intro p hp
  exact h p (List.mem_reverse.mp hp)

theorem eval_term (t : Term) (hv : Valid t.w) (ψ : Wave Four) (s : Config Four) :
    (term t *ᵥ ψ) s = linear (fun i => ψ (unrank 4 i)) (output t (rank s)) := by
  rw [term,word_star t.w hv,smul_mulVec,add_mulVec,Pi.smul_apply,Pi.add_apply,
    smul_eq_mul,action _ hv,action _ (reverse_valid hv),output,linear_charge,
    List.map_append,List.sum_append]
  rfl

def matrix (ts : List Term) := (ts.map term).sum
def row (ts : List Term) (s : ℕ) := ts.flatMap (fun t => output t s)

def proper (ts : List Term) : Bool :=
  ts.all fun t => t.w.all fun e => e.2.1 != e.2.2

theorem good {ts : List Term} (h : proper ts = true) : ∀ t ∈ ts, Valid t.w := by
  simpa [proper,List.all_eq_true,Valid] using h

theorem matrix_eval (ts : List Term) (hv : proper ts = true) (ψ : Wave Four) (s : Config Four) :
    (matrix ts *ᵥ ψ) s = linear (fun i => ψ (unrank 4 i)) (row ts (rank s)) := by
  induction ts with
  | nil => simp [matrix,row]
  | cons t ts ih =>
    have he : matrix (t::ts) = term t + matrix ts := by simp [matrix]
    have hh : proper ts = true := by
      simp only [proper,List.all_cons,Bool.and_eq_true] at hv
      exact hv.2
    rw [he,add_mulVec,Pi.add_apply,eval_term t (good hv _ List.mem_cons_self),ih hh]
    exact (linear_append _ _ _).symm

structure Block where
  ops : List Term
  data : ℕ → Row

namespace Block
variable (L : Block)

def radix : ℤ := 1152921504606846976

def equal (s : ℕ) : Bool :=
  decide (Ledger.size (row L.ops s) + Ledger.size (L.data s) < radix) &&
  (code radix (row L.ops s) == code radix (L.data s))

def valid : Bool := proper L.ops && Blocks.check L.equal 81

theorem correct (h : L.valid = true) (ψ : Wave Four) (s : Config Four) :
    (matrix L.ops *ᵥ ψ) s = linear (fun i => ψ (unrank 4 i)) (L.data (rank s)) := by
  rw [valid,Bool.and_eq_true] at h
  obtain ⟨hv,hc⟩ := h
  have ht := (Blocks.check_eq _ _).mp hc (rank s) (rank_lt s)
  simp only [equal,Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq] at ht
  rw [matrix_eval L.ops hv]
  exact agree ht.1 ht.2 _

end Block
end Tile
end Nematic
