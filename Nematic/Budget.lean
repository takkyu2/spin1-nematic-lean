module

public import Nematic.Tangent

/-!
# Linear infrared budget and a lower bound for the tensor intensity
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace Nematic


namespace Spectral

structure Budget (R : Symbol) (i : ℕ) (r a b c : ℝ) : Prop where
  pos : 0 ≤ r
  range : ∀ k, R k ∈ Set.Icc (0:ℝ) r
  const : uniform (binPoly (2*i) * R * offset) + allowance i * r * (1/5) ≤ a
  low : uniform (binPoly (2*i) * R * falling) + evenMass i * r * (21/16) ≤ b
  high : uniform (binPoly (2*i) * R * rising) + allowance i * r * (15/8) ≤ c

variable {R W : Symbol} {i j n : ℕ} {r a b c J u w : ℝ} {ω : State}

theorem Budget.bound (h : Budget R i r a b c) (hij : i ≤ j) (hu : 0 ≤ u) (hw : 0 ≤ w) :
    uniform (binPoly (2*j+1) * R * tangent u w) ≤ a + u*b + w*c := by
  obtain ⟨hp,hq,hm⟩ := rest_estimates hij
  have he (f : Symbol) (x : ℝ) (hx : 0 ≤ x) (hf : ∀ k, f k ≤ x) :
      uniform (rest i j * R * f) ≤ allowance i * r * x := by
    calc
      _ ≤ uniform (x • (r • rest i j)) := by
        refine uniform_inc _ _ (fun k => ?_)
        change rest i j k * R k * f k ≤ x * (r * rest i j k)
        rw [mul_comm r,mul_comm x]
        exact (mul_le_mul_of_nonneg_left (hf k) (mul_nonneg (hp k) (h.range k).1)).trans
          (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (h.range k).2 (hp k)) hx)
      _ ≤ _ := by
        rw [map_smul,map_smul,smul_eq_mul,smul_eq_mul,mul_comm r,mul_comm x]
        exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hq h.pos) hx
  have hd : uniform (rest i j * R * falling) ≤ evenMass i * r * (21/16) := by
    calc
      _ ≤ uniform ((21/16:ℝ) • (r • (rest i j * (1-gamma)))) := by
        refine uniform_inc _ _ (fun k => ?_)
        change rest i j k * R k * (slope k * (1-gamma k)) ≤
          21/16 * (r * (rest i j k * (1-gamma k)))
        have ht := mul_nonneg (hp k) (sub_nonneg.mpr (abs_le.mp (g_bound k)).2)
        have hy := mul_le_mul (h.range k).2 (slope_bds k).2 (slope_bds k).1 h.pos
        linarith only [mul_le_mul_of_nonneg_left hy ht]
      _ ≤ _ := by
        rw [map_smul,map_smul,smul_eq_mul,smul_eq_mul,mul_comm r,mul_comm (21/16:ℝ)]
        exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hm h.pos) (by norm_num)
  have ha := he offset (1/5) (by norm_num) (fun k => (offset_bds k).2)
  have hc := he rising (15/8) (by norm_num) rising_bd
  rw [show binPoly (2*j+1) = binPoly (2*i) + rest i j by rw [rest]; abel,tangent]
  simp only [mul_add,mul_smul_comm,add_mul,map_add,map_smul,smul_eq_mul]
  linarith only [ha,h.const,mul_le_mul_of_nonneg_left hd hu,mul_le_mul_of_nonneg_left h.low hu,
    mul_le_mul_of_nonneg_left hc hw,mul_le_mul_of_nonneg_left h.high hw]

theorem Budget.infrared_bound (h : Budget R i r a b c)
    (ha : ∀ i, lowCoeff J 1 ω i = u) (hb : ∀ i, highCoeff J 1 ω i = w)
    (hu : 0 ≤ u) (hw : 0 ≤ w) (n : ℕ) :
    uniform (majorant J ω * (highPass n * R)) ≤ a + u*b + w*c := by
  refine le_trans (uniform_inc _ _ (fun k => ?_)) (h.bound (show i ≤ i+n by omega) hu hw)
  have ht := (h.range k).1
  have hp := highPass_nn n k
  change majorant J ω k * (highPass n k * R k) ≤
    binPoly (2*(i+n)+1) k * R k * tangent u w k
  refine (mul_le_mul_of_nonneg_right (tangent_majorizes ha hb hu hw k) (mul_nonneg hp ht)).trans ?_
  linarith only [mul_le_mul_of_nonneg_right (binPoly_bound (show n ≤ 2*(i+n)+1 by omega) k)
    (mul_nonneg ht (tangent_pos hu hw k))]

theorem Budget.intensity (h : Budget R i r a b c)
    (hω : Minimizes J 1 ω) (ht : 0 ≤ 1+2*J) (hj : 0 ≤ -J)
    (ha : ∀ i, lowCoeff J 1 ω i = u) (hb : ∀ i, highCoeff J 1 ω i = w)
    (hp : Trig W) (hw : W 1 ≤ 1) (hr : ∀ k, W k ≤ R k)
    {l : ℝ} (hl : ∀ S, Spectrum (qCorr ω 0) S → l ≤ S W - (a + u*b + w*c)) :
    20 * l ≤ bragg ω := by
  obtain ⟨S,hS⟩ := static_spectrum hω.1
  obtain ⟨M,hM,hub⟩ := infrared hω ht hj
  obtain ⟨hu,hw'⟩ := coeff_pos hω ht hj ha hb
  refine (mul_le_mul_of_nonneg_left (hl S hS) (by norm_num : (0:ℝ) ≤ 20)).trans
    (zero_mode hω.1 hS hM hp hw fun n => ?_)
  exact (hM.inc _ (highPass n * R) fun k =>
    mul_le_mul_of_nonneg_left (hr k) (highPass_nn n k)).trans
    ((hub _ (fun k => mul_nonneg (highPass_nn n k) (h.range k).1)).trans
      (h.infrared_bound ha hb hu hw' n))

end Spectral
end Nematic
