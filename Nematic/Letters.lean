module

public import Nematic.Stationary
public import Nematic.Ledger

/-!
# Local commutator identities in word coordinates
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace Nematic


namespace Stencil

abbrev Bank := ℕ → Chain Cell
abbrev Polynomial := List (Chain Cell × ℤ)

def observe (ω : State) (B : Bank) (j : ℕ) := (read ω (B j)).re
def polynomial (ω : State) (r : Polynomial) : ℝ :=
  (r.map fun z => (z.2:ℝ) * (read ω z.1).re).sum
def decodeRow (B : Bank) (r : Ledger.Row) : Polynomial := r.map fun z => (B z.1,z.2)

theorem value_decode (ω : State) (B : Bank) (r : Ledger.Row) :
    Ledger.value (observe ω B) r = polynomial ω (decodeRow B r) := by
  simp [Ledger.value,polynomial,decodeRow,Function.comp_def,observe]

variable {X : Type}

def letters (p : X ↪ Cell) (w : Chain X) (es : List (X × X)) (b : Bool) : Polynomial :=
  es.flatMap fun e =>
    [(rename p ((b,e)::w),1),(rename p (w++[(b,e)]),-1)]

variable [Fintype X] {p : X ↪ Cell} {es : List (X × X)} {w : Chain X} {ω : State} {J : ℝ}

def bracket (m : Table X) (F H : Op X) := (moment m (H*F-F*H)).re

theorem letters_eval [DecidableEq X] (hp : TI ω) (hd : es.Nodup)
    (p : X ↪ Cell) (w : Chain X) (b : Bool) :
    polynomial ω (letters p w es b) =
    ∑ e ∈ es.toFinset, bracket (pull p ω) (op w) (edge (b,e)) := by
  induction es with
  | nil => simp [polynomial,letters]
  | cons e es ih =>
    obtain ⟨hn,hh⟩ := List.nodup_cons.mp hd
    rw [List.toFinset_cons,Finset.sum_insert (by simpa using hn),← ih hh]
    have he := local_read hp p ((b,e)::w)
    have hf := local_read hp p (w++[(b,e)])
    rw [op_cons] at he
    rw [op_append,show op [(b,e)] = edge (b,e) by simp [op]] at hf
    simp only [polynomial,letters,List.flatMap_cons,List.cons_append,List.nil_append,List.map_cons,
      List.sum_cons,bracket,moment_sub,Complex.sub_re,he,hf,Int.cast_one,Int.cast_neg]
    ring

theorem bracket_edge (m : Table X) (F : Op X) (J : ℝ) (e : X × X) (h : e.1 ≠ e.2) :
    bracket m F ((J:ℂ) • dotSpin e.1 e.2 - ((1:ℝ):ℂ) • dotSpin e.1 e.2 ^ 2) =
    J * bracket m F (edge (false,e)) - (1+J) * bracket m F (edge (true,e)) := by
  rw [dot_sq h]
  simp only [bracket,dot_eq,edge,Bool.false_eq_true,ite_false,ite_true,Complex.ofReal_one,
    one_smul,sub_mul,mul_sub,add_mul,mul_add,one_mul,mul_one,smul_mul_assoc,mul_smul_comm,
    moment_sub,moment_add,moment_smul,Complex.sub_re,Complex.add_re,Complex.re_ofReal_mul]
  ring

theorem rule [DecidableEq X] {S : X → Prop}
    (hm : Minimizes J 1 ω) (ht : 0 ≤ 1+2*J) (hu : 0 ≤ -J)
    (he : Neighborhood p es.toFinset S) (hd : es.Nodup) (hw : within w S)
    (B : Bank) {r s : Ledger.Row}
    (hr : decodeRow B r = letters p w es false)
    (hs : decodeRow B s = letters p w es true) :
    J * Ledger.value (observe ω B) r - (1+J) * Ledger.value (observe ω B) s = 0 := by
  rw [value_decode,value_decode,hr,hs,letters_eval hm.1 hd,letters_eval hm.1 hd,
    Finset.mul_sum,Finset.mul_sum,← Finset.sum_sub_distrib]
  have h := stationary hm ht hu he _ (quiet w hw)
  simp only [hamiltonian,Finset.sum_mul,Finset.mul_sum,← Finset.sum_sub_distrib,moment_sum,
    Complex.re_sum] at h
  refine Eq.trans ?_ h
  exact Finset.sum_congr rfl fun e he' => (bracket_edge _ _ _ e (he.simple e he').1).symm

end Stencil
end Nematic
