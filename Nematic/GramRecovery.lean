module

public import Nematic.GramRadix

/-!
# Extraction of the central coefficient from signed convolutions
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace Nematic


namespace Gram
open Polynomial Finset

theorem recover (p : ℤ[X]) (k : ℕ) (h : ∀ d ≤ k, 0 ≤ p.coeff d ∧ p.coeff d < base) :
    (p.eval base / base^k) % base = p.coeff k := by
  induction k generalizing p with
  | zero =>
    have h₀ := congrArg (Polynomial.eval base) (divX_mul_X_add p)
    rw [eval_add,eval_mul,eval_X,eval_C] at h₀
    rw [pow_zero,Int.ediv_one,← h₀,add_comm,Int.add_mul_emod_self_right,
      Int.emod_eq_of_lt (h 0 le_rfl).1 (h 0 le_rfl).2]
  | succ k ih =>
    have hd : p.eval base / base = p.divX.eval base := by
      have h₀ := congrArg (Polynomial.eval base) (divX_mul_X_add p)
      rw [eval_add,eval_mul,eval_X,eval_C] at h₀
      have h1 := h 0 (by omega)
      rw [← h₀,add_comm,Int.add_mul_ediv_right _ _ base_pos.ne',
        Int.ediv_eq_zero_of_lt h1.1 h1.2,zero_add]
    rw [pow_succ',← Int.ediv_ediv_of_nonneg base_pos.le,hd,ih _ (by
      intro d hd'
      rw [coeff_divX]
      exact h _ (by omega)),coeff_divX]

theorem recover_mod {n : ℤ} {p : ℤ[X]} (hp : n ≡ p.eval base [ZMOD cap])
    (h : ∀ d ≤ 63, 0 ≤ p.coeff d ∧ p.coeff d < base) :
    (n / base^63) % base = p.coeff 63 := by
  obtain ⟨a,ha⟩ := Int.modEq_iff_dvd.mp hp
  have he : p.eval base = n + (a*base) * base^63 := by
    rw [sub_eq_iff_eq_add.mp ha,cap,show 64=63+1 from rfl,pow_succ]
    ring
  rw [← recover p 63 h,he,Int.add_mul_ediv_right _ _ (pow_ne_zero _ base_pos.ne'),
    Int.add_mul_emod_self_right]

def product (P : Page) (i j b : ℕ) :=
  codePoly (signedLane (direct P i) b) * codePoly (signedLane (reversed P j) (15-b))

def blocks (i : ℕ) := (i >>> 6)+1
theorem blocks_eq (i : ℕ) : blocks i = i / 64 + 1 := by
  rw [blocks,Nat.shiftRight_eq_div_pow]

def convolution (P : Page) (i j : ℕ) :=
  (∑ b ∈ range (blocks j), product P i j b) + codePoly (fun _ => center)

theorem pieces_poly (P : Page) (i j n : ℕ) :
    (pieces P i j n:ℤ) ≡ (∑ b ∈ range n, product P i j b).eval base [ZMOD cap] := by
  induction n with
  | zero => simp [pieces,Int.ModEq]
  | succ n ih =>
    rw [pieces,Nat.cast_add,Nat.cast_mul,sum_range_succ,eval_add,product,eval_mul]
    exact ih.add ((chunk_poly _ _).mul (chunk_poly _ _))

set_option exponentiation.threshold 5000 in
theorem scalar_eq (P : Page) (i j : ℕ) (h : ∀ d ≤ 63, 0 ≤ (convolution P i j).coeff d ∧
    (convolution P i j).coeff d < base) :
    (scalar P i j:ℤ) = (convolution P i j).coeff 63 := by
  let y := pieces P i j (blocks j) + 9223372036854775808 * replicateBits 1 64 6
  have hy : (y:ℤ) ≡ (convolution P i j).eval base [ZMOD cap] := by
    rw [convolution,eval_add,eval_code]
    unfold y
    rw [Nat.cast_add,Nat.cast_mul,repeated_unit,← Finset.mul_sum,
      show ((9223372036854775808:ℕ):ℤ)=center by decide]
    exact (pieces_poly _ _ _ _).add_right _
  have he : scalar P i j = (y / (2^64)^63) % 2^64 := by
    rw [scalar,show 18446744073709551615 = (2:ℕ)^64-1 by decide,
      Nat.and_two_pow_sub_one_eq_mod,Nat.shiftRight_eq_div_pow,pow_mul]
    rfl
  rw [he,Int.natCast_emod,Int.natCast_ediv,Nat.cast_pow,Nat.cast_pow,Nat.cast_ofNat]
  exact recover_mod hy h

end Gram
end Nematic
