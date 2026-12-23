module

public import Nematic.Majorize

/-!
# Integer recurrence for the finite Fourier budgets
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace Nematic


namespace Spectral

def fact : ℕ → ℕ
  | 0 => 1
  | n+1 => (n+1) * fact n

def chooseF (n k : ℕ) : ℕ := if k ≤ n then fact n / (fact k * fact (n-k)) else 0

def walkF (n a : ℕ) : ℕ := if (a+n)%2 = 0 then chooseF n ((a+n)/2) else 0
def cb (n : ℕ) : ℕ := chooseF (2*n) n

theorem fact_eq (n : ℕ) : fact n = Nat.factorial n := by
  induction n <;> simp [fact,Nat.factorial_succ, *]

theorem chooseF_eq (n k : ℕ) : chooseF n k = Nat.choose n k := by
  simp only [chooseF,fact_eq]
  split
  · exact (Nat.choose_eq_factorial_div_factorial ‹_›).symm
  · exact (Nat.choose_eq_zero_of_lt (by omega)).symm

theorem cb_eq (n : ℕ) : cb n = Nat.centralBinom n := chooseF_eq _ _

theorem walks_neg (n : ℕ) (a : ℤ) : walks n (-a) = walks n a := by
  induction n generalizing a with
  | zero => simp
  | succ n ih =>
    rw [walks_step,walks_step,show -a+1 = -(a-1) by abel,
      show -a-1 = -(a+1) by abel,ih,ih,add_comm]

theorem walkF_eq (n : ℕ) (a : ℤ) : walkF n a.natAbs = walks n a := by
  have hs (m : ℕ) : walkF n m = walks n (m:ℤ) := by
    unfold walkF walks
    rw [chooseF_eq,show ((m:ℤ)+n).toNat=m+n by omega]
    split_ifs <;> first | rfl | omega
  rw [hs,Int.natCast_natAbs]
  rcases le_total 0 a with h|h
  · rw [abs_of_nonneg h]
  · rw [abs_of_nonpos h,walks_neg]

def numerator (a b d : ℕ) : ℕ → ℕ
  | 0 => 0
  | n+1 => 16 * (numerator a b d n + cb n * walkF (n+d) a * walkF (n+d) b)

def momentDen (n : ℕ) : ℕ := 256 * 16^n

def fourierNum (n d : ℕ) (x : Cell) :=
  4^(4-d) * numerator (x.1+x.2).natAbs (x.1-x.2).natAbs d n

theorem numerator_integral (n d : ℕ) (x : Cell) :
    uniform (binPoly n * cs x * gamma^d) * (4^d * 16^n) =
      numerator (x.1+x.2).natAbs (x.1-x.2).natAbs d n := by
  induction n with
  | zero => simp [binPoly,numerator]
  | succ n ih =>
    rw [binPoly_step,add_mul,add_mul,map_add,smul_mul_assoc,smul_mul_assoc,
      show gamma ^ n * cs x * gamma ^ d = gamma^(n+d) * cs x by rw [pow_add]; ring,
      map_smul,smul_eq_mul,walk_integral,numerator,cb_eq,walkF_eq,walkF_eq]
    push_cast
    rw [← ih,bin,pow_add,pow_succ (16:ℝ),
      show (16:ℝ)^n=4^n*4^n by rw [← mul_pow]; norm_num]
    field_simp

theorem fourierNum_eq (n d : ℕ) (hd : d ≤ 4) (x : Cell) :
    uniform (binPoly n * cs x * gamma^d) * momentDen n = fourierNum n d x := by
  unfold momentDen fourierNum
  push_cast
  rw [← numerator_integral,show (256:ℝ)=4^(4-d)*4^d by rw [← pow_add,Nat.sub_add_cancel hd]; norm_num]
  ring

def sumNum (n d : ℕ) (s : Ledger.Row) : ℤ :=
  (s.map fun z => z.2 * (fourierNum n d (Ledger.pos z.1):ℤ)).sum

theorem sumNum_eq (n d : ℕ) (hd : d ≤ 4) (s : Ledger.Row) :
    uniform (binPoly n * Ledger.series s * gamma^d) * momentDen n = sumNum n d s := by
  induction s with
  | nil => simp [sumNum,Ledger.series]
  | cons z s ih =>
    rcases z with ⟨j,x⟩
    rw [Ledger.series_cons,mul_add,add_mul,map_add,mul_smul_comm,smul_mul_assoc,
      map_smul,smul_eq_mul,add_mul,ih,mul_assoc,fourierNum_eq n d hd]
    simp [sumNum]

end Spectral
end Nematic
