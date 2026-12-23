module

public import Nematic.GramRecovery

/-!
# Signed convolution bounds and exact recovery of the full Gram pairing
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace Nematic


namespace Gram
open Polynomial Finset

variable {b k d : ℕ}

theorem reverse_lane (P : Page) (j : ℕ) (hb : b < 16) (hk : k < 64) :
    signedLane (reversed P j) (15-b) k = signedLane (direct P j) b (63-k) := by
  rw [signedLane,signedLane,lane_rev _ _ (by omega),
    show 1023-(64*(15-b)+k) = 64*b+(63-k) by omega]

theorem lane_bound (P : Page) (i : ℕ) (hb : b < 16) (hk : k < 64) :
    |signedLane (direct P i) b k| ≤ offset := by
  have h := lane_lt P i (show 64*b+k < 1024 by omega)
  rw [signedLane,abs_le,offset]
  omega

theorem product_coeff (P : Page) (i j : ℕ) (hb : b < 16) (hd : d ≤ 63) :
    (product P i j b).coeff d =
      ∑ k ∈ range 64, signedLane (direct P i) b k *
        (if k ≤ d then signedLane (direct P j) b (63-(d-k)) else 0) := by
  rw [product,codePoly,Finset.sum_mul,finsetSum_coeff]
  refine sum_congr rfl fun k _ => ?_
  rw [← C_mul_X_pow_eq_monomial,mul_assoc,coeff_C_mul,coeff_X_pow_mul',
    coeff_code,ite_eq_left (by omega : d-k <64),reverse_lane _ _ hb (by omega)]

theorem product_bound (P : Page) (i j : ℕ) (hb : b < 16) (hd : d ≤ 63) :
    |(product P i j b).coeff d| ≤ 64 * (offset*offset) := by
  rw [product_coeff P i j hb hd]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ ∑ _ ∈ range 64, offset*offset := by
      refine sum_le_sum fun k hk => ?_
      rw [abs_mul]
      refine mul_le_mul (lane_bound _ _ hb (mem_range.mp hk)) ?_ (abs_nonneg _) (by decide)
      split
      · exact lane_bound _ _ hb (by omega)
      · rw [abs_zero]; decide
    _ = _ := by simp

theorem blocks_small {j : ℕ} (hj : j < 1024) : blocks j ≤ 16 := by rw [blocks_eq]; omega

theorem tight (P : Page) (i : ℕ) {j : ℕ} (hj : j < 1024) (hd : d ≤ 63) :
    0 ≤ (convolution P i j).coeff d ∧ (convolution P i j).coeff d < base := by
  rw [convolution,coeff_add,finsetSum_coeff,coeff_code,ite_eq_left (by omega)]
  have hi : |∑ b ∈ range (blocks j), (product P i j b).coeff d| ≤
      16 * (64 * (offset*offset)) := by
    refine (abs_sum_le_sum_abs _ _).trans ?_
    have hl := blocks_small hj
    calc
      _ ≤ ∑ _ ∈ range (blocks j), 64 * (offset*offset) := by
        refine sum_le_sum fun b hb => product_bound P i j ((mem_range.mp hb).trans_le hl) hd
      _ = (blocks j:ℤ) * (64 * (offset*offset)) := by simp
      _ ≤ _ := by
        refine mul_le_mul_of_nonneg_right ?_ (by decide)
        exact_mod_cast hl
  rw [abs_le] at hi
  unfold offset at hi
  unfold center base
  omega

def feature (P : Page) (i b k : ℕ) : ℤ :=
  if b < blocks i then signedLane (direct P i) b k else 0

def approx (P : Page) (i j : ℕ) : ℤ :=
  ∑ b ∈ range 16, ∑ k ∈ range 64, feature P i b k * feature P j b k

theorem approx_symm (P : Page) (i j : ℕ) : approx P i j = approx P j i := by
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => mul_comm _ _

theorem scalar_value (P : Page) {i j : ℕ} (hi : i < 1024) (hj : j ≤ i) :
    (scalar P i j:ℤ) = approx P i j + center := by
  have h := blocks_small (hj.trans_lt hi)
  have hl : blocks j ≤ blocks i := by rw [blocks_eq,blocks_eq]; omega
  rw [scalar_eq _ _ _ (fun _ => tight _ _ (hj.trans_lt hi)),convolution,coeff_add,
    coeff_code,ite_eq_left (by decide),finsetSum_coeff,approx]
  congr 1
  refine Eq.trans ?_ (sum_subset (s₁:=range (blocks j)) (s₂:=range 16)
    (range_mono h) (by
      intro b _ hb
      have hb' := mt (mem_range (n:=blocks j) (m:=b)).mpr hb
      simp [feature,hb']))
  refine sum_congr rfl fun b hb => ?_
  have hk := mem_range.mp hb
  rw [product_coeff _ _ _ (hk.trans_le h) le_rfl]
  refine sum_congr rfl fun k hk' => ?_
  have hv := mem_range.mp hk'
  rw [ite_eq_left (by omega),show 63-(63-k)=k by omega,feature,feature,ite_eq_left hk,
    ite_eq_left (hk.trans_le hl)]

end Gram
end Nematic
