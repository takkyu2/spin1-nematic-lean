module

public import Nematic.Ledger

/-!
# Integer rows act on arbitrary complex amplitudes
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace Nematic


namespace Ledger

def linear (f : ℕ → ℂ) (r : Row) := (r.map fun z => (z.2:ℂ) * f z.1).sum

@[simp] theorem linear_nil (f : ℕ → ℂ) : linear f [] = 0 := rfl

theorem linear_cons (f : ℕ → ℂ) (i : ℕ) (x : ℤ) (r : Row) :
    linear f ((i,x)::r) = x * f i + linear f r := by simp [linear]

theorem linear_append (f : ℕ → ℂ) (r s : Row) :
    linear f (r++s) = linear f r + linear f s := by simp [linear]

theorem parts (f : ℕ → ℂ) (r : Row) :
    (linear f r).re = value (fun i => (f i).re) r ∧
    (linear f r).im = value (fun i => (f i).im) r := by
  induction r with
  | nil => simp [value]
  | cons z r ih =>
    rcases z with ⟨i,a⟩
    simp [linear_cons,value_cons,Complex.mul_re,Complex.mul_im,ih]

theorem agree {b : ℤ} {r s : Row} (hs : size r + size s < b) (hc : code b r = code b s)
    (f : ℕ → ℂ) : linear f r = linear f s := by
  apply Complex.ext
  · rw [(parts _ _).1,(parts _ _).1]; exact congr hs hc _
  · rw [(parts _ _).2,(parts _ _).2]; exact congr hs hc _

def charge (w : ℤ) (s : List ℕ) : Row := s.map fun i => (i,w)

theorem linear_charge (f : ℕ → ℂ) (w : ℤ) (s : List ℕ) :
    linear f (charge w s) = w * (s.map f).sum := by
  induction s with
  | nil => simp [charge]
  | cons i s ih =>
    change linear f ((i,w)::charge w s) = _
    rw [linear_cons,ih,List.map_cons,List.sum_cons,mul_add]

theorem size_charge (w : ℤ) (s : List ℕ) :
    size (charge w s) = (s.length:ℤ) * |w| := by
  simp [charge,size,Function.comp_def]

theorem size_nn (r : Row) : 0 ≤ size r := (abs_nonneg _).trans (split r 0).2.1

end Ledger
end Nematic
