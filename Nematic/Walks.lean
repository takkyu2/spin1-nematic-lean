module

public import Nematic.Singularity

/-!
# Exact Fourier moments by rotating the square-lattice walk
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace Nematic


namespace Spectral

def walks (n : ℕ) (a : ℤ) : ℕ :=
  if 0 ≤ a + n ∧ (a + n) % 2 = 0 then Nat.choose n ((a+n).toNat / 2) else 0

@[simp] theorem walks_zero (a : ℤ) : walks 0 a = if a = 0 then 1 else 0 := by
  unfold walks
  by_cases ha : a = 0
  · simp [ha]
  rw [ite_eq_right ha]
  split
  · apply Nat.choose_eq_zero_of_lt; omega
  · rfl

theorem walks_step (n : ℕ) (a : ℤ) : walks (n+1) a = walks n (a+1) + walks n (a-1) := by
  unfold walks
  by_cases h : 0 ≤ a + (n+1:ℕ) ∧ (a + (n+1:ℕ)) % 2 = 0
  · rw [ite_eq_left h,ite_eq_left (by omega)]
    by_cases hz : a + (n+1:ℕ) = (0:ℤ)
    · rw [ite_eq_right (by omega),hz,show a+1+n=0 by omega]
      simp
    · rw [ite_eq_left (by omega),show (a+(n+1:ℕ)).toNat / 2 = (a-1+n).toNat / 2 + 1 by omega,
        show (a+1+n).toNat / 2 = (a-1+n).toNat / 2 + 1 by omega,Nat.choose,add_comm]
  · rw [ite_eq_right h,ite_eq_right (by omega),ite_eq_right (by omega),add_zero]

theorem walks_even (n : ℕ) : walks (2*n) 0 = Nat.centralBinom n := by
  simp [walks,Nat.centralBinom]
  congr 1
  omega

theorem walks_odd (n : ℕ) : walks (2*n+1) 0 = 0 := by
  unfold walks
  rw [ite_eq_right (by omega)]

theorem gamma_mul (x : Cell) :
    gamma * cs x = (1/4:ℝ) • ((cs (x + step false) + cs (x - step false)) +
      (cs (x + step true) + cs (x - step true))) := by
  rw [mul_comm,gamma,mul_smul_comm,mul_add,cs_mul,cs_mul]
  module

theorem walk_integral (n : ℕ) (x : Cell) : uniform (gamma^n * cs x) =
    (walks n (x.1+x.2) : ℝ) * (walks n (x.1-x.2) : ℝ) / 4^n := by
  induction n generalizing x with
  | zero =>
    simp only [pow_zero,one_mul,uniform_cs,walks_zero,div_one]
    split_ifs <;> simp_all only [Nat.cast_one,Nat.cast_zero,one_mul,zero_mul,mul_zero]
    all_goals simp_all only [Prod.ext_iff,Prod.fst_zero,Prod.snd_zero]; omega
  | succ n ih =>
    rw [pow_succ,mul_assoc,gamma_mul,mul_smul_comm]
    simp only [mul_add,map_smul,map_add,smul_eq_mul,ih,step,ite_true,
      Bool.false_eq_true,ite_false,Prod.fst_add,Prod.snd_add,Prod.fst_sub,Prod.snd_sub,
      add_zero,sub_zero]
    rw [walks_step,walks_step]
    push_cast
    rw [pow_succ,show x.1 + 1 + x.2 = x.1 + x.2 + 1 by abel,
      show x.1 - 1 + x.2 = x.1 + x.2 - 1 by abel,
      show x.1 + 1 - x.2 = x.1 - x.2 + 1 by abel,
      show x.1 - 1 - x.2 = x.1 - x.2 - 1 by abel,
      show x.1 + (x.2 + 1) = x.1 + x.2 + 1 by abel,
      show x.1 + (x.2 - 1) = x.1 + x.2 - 1 by abel,
      show x.1 - (x.2 + 1) = x.1 - x.2 - 1 by abel,
      show x.1 - (x.2 - 1) = x.1 - x.2 + 1 by abel]
    ring

theorem even_integral (n : ℕ) : uniform (gamma^(2*n)) = bin n ^ 2 := by
  have he := walk_integral (2*n) 0
  simp only [cs_zero,mul_one,Prod.fst_zero,Prod.snd_zero,add_zero,sub_zero,walks_even] at he
  rw [he,bin,div_pow,← pow_mul,mul_comm n 2,sq]

theorem odd_integral (n : ℕ) : uniform (gamma^(2*n+1)) = 0 := by
  simpa only [cs_zero,mul_one,Prod.fst_zero,Prod.snd_zero,add_zero,sub_zero,walks_odd,
    Nat.cast_zero,mul_zero,zero_div] using walk_integral (2*n+1) 0

end Spectral
end Nematic
