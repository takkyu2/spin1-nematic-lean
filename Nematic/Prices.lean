module

public import Nematic.BudgetNum

/-!
# Exact arithmetic sufficient for each infrared budget
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace Nematic


namespace Spectral
open Ledger

def paid (i : ℕ) (d q amount x y : ℤ) : Prop :=
  q * (x + y) ≤ amount * 3920 * d * (momentDen (2*i) : ℤ)

theorem paid_bound {i : ℕ} {d q amount x y : ℤ} (hd : 0 < d) (hq : 0 < q)
    (h : paid i d q amount x y) (s : Row) (X : Symbol) (v : ℝ)
    (hx : 3920 * uniform (binPoly (2*i) * series s * X) * momentDen (2*i) = x)
    (hy : 3920 * v * d * momentDen (2*i) = y) :
    uniform (binPoly (2*i) * filterPoly d s * X) + v ≤ (amount:ℝ) / q := by
  have hh : (q:ℝ) * ((x:ℝ) + y) ≤ amount * 3920 * d * (momentDen (2*i):ℝ) := by
    unfold paid at h
    exact_mod_cast h
  rw [← hx,← hy] at hh
  rw [filterPoly,mul_smul_comm,smul_mul_assoc,map_smul,smul_eq_mul,← div_eq_inv_mul]
  have hp := momentDen_pos (2*i)
  field_simp
  apply le_of_mul_le_mul_right _ hp
  linarith only [hh]

def charge (i : ℕ) (r : ℤ) : ℤ := lastNum i * r
def whole (i : ℕ) (r : ℤ) : ℤ := (2*(i:ℤ)+2)*charge i r

theorem price {s : Row} {i : ℕ} {d q a b c r : ℤ}
    (hd : 0 < d) (hq : 0 < q) (he : 0 ≤ r)
    (hp : ∀ k, filterPoly d s k ∈ Set.Icc (0:ℝ) ((r:ℝ)/d))
    (ha : paid i d q a (m0 (2*i) s) (784 * whole i r))
    (hb : paid i d q b (mL (2*i) s) (5145 * charge i r))
    (hc : paid i d q c (mH (2*i) s) (7350 * whole i r)) :
    Budget (filterPoly d s) i ((r:ℝ)/d) (a/q) (b/q) (c/q) := by
  refine ⟨by positivity, hp, ?_, ?_, ?_⟩
  · apply paid_bound hd hq ha s _ _ (eval_offset _ _)
    unfold whole charge allowance
    push_cast
    rw [← lastNum_eq]
    field_simp
    ring
  · apply paid_bound hd hq hb s _ _ (eval_falling _ _)
    unfold charge
    push_cast
    rw [← lastNum_eq]
    field_simp
    ring
  · apply paid_bound hd hq hc s _ _ (eval_rising _ _)
    unfold whole charge allowance
    push_cast
    rw [← lastNum_eq]
    field_simp
    ring

end Spectral
end Nematic
