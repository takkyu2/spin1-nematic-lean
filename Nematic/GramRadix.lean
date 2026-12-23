module

public import Nematic.GramReverse

/-!
# Signed 64-bit lanes as polynomial evaluations modulo a power
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace Nematic


namespace Gram

open Polynomial Finset

def base : ℤ := 2^64
def center : ℤ := 2^63
def offset : ℤ := 2^26
def cap : ℤ := base^64

theorem base_pos : 0 < base := by decide

theorem low_digits (w x n : ℕ) :
    x % (2^w)^n = ∑ i ∈ range n, (x >>> (w*i)) % (2^w) * (2^w)^i := by
  induction n with
  | zero => simp [Nat.mod_one]
  | succ n ih =>
    rw [pow_succ,Nat.mod_mul,ih,sum_range_succ,Nat.shiftRight_eq_div_pow,← pow_mul,
      mul_comm (2^(w*n))]

theorem mod_low (x : ℕ) :
    (x:ℤ) ≡ ((x % (2^64)^64 : ℕ) : ℤ) [ZMOD cap] := by
  rw [Int.natCast_emod,Nat.cast_pow,Nat.cast_pow,Nat.cast_ofNat]
  exact Int.ModEq.symm (show (x:ℤ) % cap ≡ x [ZMOD cap] by simp [Int.ModEq])

theorem folded_low (x b : ℕ) :
    ((x >>> ((64*64)*b) : ℕ):ℤ) ≡
      ∑ i ∈ range 64, (lane x (64*b+i):ℤ) * base^i [ZMOD cap] := by
  refine (mod_low _).trans ?_
  rw [low_digits,Nat.cast_sum]
  unfold Int.ModEq
  apply congrArg (fun t => t % cap)
  refine sum_congr rfl fun i _ => ?_
  simp only [Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat,base,lane,Nat.shiftRight_eq_div_pow,
    Nat.div_div_eq_div_mul,← pow_add,
    show 64*64*b+64*i=64*(64*b+i) by ring]

theorem repeated_unit : (replicateBits 1 64 6 : ℤ) = ∑ i ∈ range 64, base^i := by
  rw [replicated _ _ _ (by decide),mask,spaced_sum (by decide)]
  simp only [Nat.shiftLeft_eq,one_mul,pow_one,show (2-1:ℕ) = 1 from rfl,Nat.cast_sum,
    Nat.cast_pow,Nat.cast_ofNat,base]
  rfl

def codePoly (v : ℕ → ℤ) : ℤ[X] := ∑ i ∈ range 64, monomial i (v i)

theorem eval_code (v : ℕ → ℤ) : (codePoly v).eval base = ∑ i ∈ range 64, v i * base^i := by
  simp [codePoly,eval_finsetSum,eval_monomial]

theorem coeff_code (v : ℕ → ℤ) (j : ℕ) :
    (codePoly v).coeff j = if j < 64 then v j else 0 := by
  rw [codePoly,finsetSum_coeff]
  simp [coeff_monomial,Finsupp.single_apply]

def signedLane (x b k : ℕ) := (lane x (64*b+k):ℤ) - offset

set_option exponentiation.threshold 5000 in
theorem chunk_poly (x b : ℕ) :
    (chunk x b:ℤ) ≡ (codePoly (signedLane x b)).eval base [ZMOD cap] := by
  let z := x >>> ((64*64)*b)
  let t := 67108864 * replicateBits 1 64 6
  have ht : t ≤ 2^(64*64) := by unfold t; decide +kernel
  have eq : chunk x b = (z + (2^(64*64)-t)) % (2^64)^64 := by
    rw [chunk,Nat.shiftLeft_eq 1,one_mul,Nat.and_two_pow_sub_one_eq_mod,pow_mul]
  rw [eq]
  refine (mod_low _).symm.trans ?_
  rw [Nat.cast_add,Nat.cast_sub ht,Nat.cast_pow,Nat.cast_ofNat,pow_mul]
  have hh : ((2:ℤ)^64)^64 ≡ 0 [ZMOD cap] := Int.modulus_modEq_zero
  refine ((folded_low x b).add (hh.sub (Int.ModEq.refl (↑t:ℤ)))).trans ?_
  unfold Int.ModEq
  apply congrArg (fun t => t % cap)
  rw [eval_code]
  simp only [signedLane,sub_mul,sum_sub_distrib,← Finset.mul_sum,t,Nat.cast_mul,repeated_unit]
  rw [show ((67108864:ℕ):ℤ) = offset by decide]
  ring

end Gram
end Nematic
