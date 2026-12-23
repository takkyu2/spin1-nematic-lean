module

public import Nematic.ReflectTotal
public import Nematic.Deficit

/-!
# Finite-volume Gaussian domination for the spin-one model
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace Nematic


open Matrix Mirror
variable {X : Type} {L : ℕ} {J K : ℝ}

def rSize (A : Mat) : ℝ := ∑ i : Ind, (A i.1 i.2).re^2
def mSite (m : Table X) (x : X) (A : Mat) : ℝ :=
  ∑ i : Ind, (A i.1 i.2 * m [(x,i)]).re
def offset (m : Table X) (A : Mat) (v : X → ℝ) (x y : X) :=
  (v x - v y) * (mSite m x A - mSite m y A) -
    (v x - v y)^2 / 2 * rSize A * (m []).re
def fieldPay (E : Bonds X) (m : Table X) (A : Mat) (v : X → ℝ) :=
  ∑ e ∈ E, offset m A v e.1 e.2

theorem mSite_eq [Fintype X] {m : Table X} (h : Rep m) (x : X) (A : Mat) :
    mSite m x A = (moment m (put x A)).re := by
  have he (i : Ind) : moment m (unitOp x i) = m [(x,i)] := by
    simpa [wordOp] using h.word [(x,i)]
  simp only [mSite,put,moment_sum,moment_smul,he,Complex.re_sum]

theorem bare_gain [Fintype X] (J K : ℝ) (ψ : Wave X) (h : mass ψ = 1) (x y : X) :
    gain J K (pureMoments ψ) x y = K - bare (K+2*J) (-J) ψ x y := by
  have he (a b : Ind) : pureMoments ψ [(x,a),(y,b)] = ev ψ (unitOp x a * unitOp y b) := by
    simp [pureMoments,wordOp]
  have h1 : (∑ a : Ind, prodMean ψ x y a.swap a) = ∑ a : Ind, prodMean ψ x y a a.swap :=
    sum_swap (fun a => prodMean ψ x y a a.swap)
  simp only [bare,sqPair,Finset.sum_add_distrib,h1,sum_swap (fun a => prodMean ψ x y a a)]
  simp only [gain,ensemble_empty (pure_ensemble h),he,Complex.one_re,prodMean,Fintype.sum_prod_type,
    Prod.swap_prod_mk,Finset.sum_add_distrib,← Finset.mul_sum]
  ring

theorem bare_total (J K : ℝ) (ψ : Wave (Site L)) (h : mass ψ = 1) :
    score J K (torus L).edges (pureMoments ψ) =
      2 * volume L * K - total (bare (K+2*J) (-J)) ψ := by
  rw [score_torus,Finset.sum_comm]
  simp only [bare_gain J K ψ h,Finset.sum_sub_distrib,Finset.sum_const,Finset.card_univ,
    nsmul_eq_mul,Fintype.card_bool,Nat.cast_ofNat,total,volume]
  ring

theorem offset_le [Fintype X] (hK : 0 ≤ K) (ψ : Wave X) (h : mass ψ = 1) (A : Mat)
    (ha : ∀ i j, (A i j).im = 0) (v : X → ℝ) (x y : X) :
    K * offset (pureMoments ψ) A v x y ≤ levy (K+2*J) (-J) ψ x y := by
  have he (z : X) : mSite (pureMoments ψ) z A =
      ∑ i : Ind, (A i.1 i.2).re * siteMean ψ z i := by
    simp [mSite,pureMoments,siteMean,wordOp,Complex.mul_re,ha]
  rw [offset,he,he,ensemble_empty (pure_ensemble h),Complex.one_re,mul_one,levy,
    show K + 2*J + 2 * -J = K by ring,div_mul_eq_mul_div K,mul_div_assoc]
  apply mul_le_mul_of_nonneg_left _ hK
  simp only [rSize,← Finset.sum_sub_distrib,Finset.mul_sum,Finset.sum_div]
  refine Finset.sum_le_sum fun i _ => ?_
  nlinarith only [sq_nonneg ((v x-v y) * (A i.1 i.2).re -
    (siteMean ψ x i - siteMean ψ y i))]

theorem gaussian_pure (hL : Even (L+3)) (ht : 0 ≤ K + 2*J) (hu : 0 ≤ -J)
    {ψ : Wave (Site L)} (h : mass ψ = 1) {A : Mat}
    (ha : ∀ i j, (A i j).im = 0) (v : Site L → ℝ) :
    score J K (torus L).edges (pureMoments ψ) +
      K * fieldPay (torus L).edges (pureMoments ψ) A v ≤ boxPressure J K L * volume L := by
  obtain ⟨φ,hφ,hb⟩ := dominate hL ht hu h
  obtain ⟨g,_,hg⟩ := exists_ground J K (torus L).edges
  have hs := hg.2 _ (pure_ensemble hφ)
  rw [bare_total _ _ _ hφ] at hs
  have hq : K * fieldPay (torus L).edges (pureMoments ψ) A v ≤
      total (levy (K+2*J) (-J)) ψ := by
    rw [fieldPay,torusEdges,Finset.sum_image (torusEdge_injective L).injOn,
      Fintype.sum_prod_type,Finset.sum_comm,Finset.mul_sum]
    refine Finset.sum_le_sum fun a _ => ?_
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun x _ => offset_le (by linarith) _ h A ha v x _
  rw [bare_total _ _ _ h,box_value hg]
  simp only [total,cost,Finset.sum_sub_distrib] at hb hq ⊢
  unfold total at hs
  linarith

theorem fieldPay_add (E : Bonds X) (m n : Table X) (A : Mat) (v : X → ℝ) :
    fieldPay E (m+n) A v = fieldPay E m A v + fieldPay E n A v := by
  rw [fieldPay,fieldPay,fieldPay,← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro e _
  simp only [offset,mSite,Pi.add_apply,mul_add,Complex.add_re,Finset.sum_add_distrib]
  ring

theorem fieldPay_scale (E : Bonds X) (c : ℝ) (m : Table X) (A : Mat) (v : X → ℝ) :
    fieldPay E (c • m) A v = c * fieldPay E m A v := by
  have he (x : X) : mSite (c • m) x A = c * mSite m x A := by
    simp only [mSite,Pi.smul_apply,mul_smul_comm,Complex.smul_re,smul_eq_mul,Finset.mul_sum]
  simp only [fieldPay,offset,he,Pi.smul_apply,Complex.smul_re,smul_eq_mul,Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => by ring

theorem gaussian (hL : Even (L+3)) (ht : 0 ≤ K + 2*J) (hu : 0 ≤ -J)
    {m : Table (Site L)} (h : Rep m) {A : Mat}
    (ha : ∀ i j, (A i j).im = 0) (v : Site L → ℝ) :
    score J K (torus L).edges m + K * fieldPay (torus L).edges m A v ≤
      boxPressure J K L * volume L * (m []).re := by
  obtain ⟨ψ,rfl⟩ := h
  unfold family
  suffices ∀ s : Finset (Config (Site L)),
      score J K (torus L).edges (∑ i ∈ s, pureMoments (ψ i)) +
      K * fieldPay (torus L).edges (∑ i ∈ s, pureMoments (ψ i)) A v ≤
      boxPressure J K L * volume L * ((∑ i ∈ s, pureMoments (ψ i)) []).re from this _
  intro s
  induction s using Finset.induction_on with
  | empty => simp [score,gain,fieldPay,offset,mSite]
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi,score_add,fieldPay_add,Pi.add_apply,Complex.add_re]
    have he : score J K (torus L).edges (pureMoments (ψ i)) +
        K * fieldPay (torus L).edges (pureMoments (ψ i)) A v ≤
        boxPressure J K L * volume L * (pureMoments (ψ i) []).re := by
      obtain ⟨φ,hφ,hi⟩ := pure_normalize (ψ i)
      rw [hi,score_scale,fieldPay_scale,Pi.smul_apply,ensemble_empty (pure_ensemble hφ),
        Complex.smul_re,Complex.one_re,smul_eq_mul]
      linarith only [mul_le_mul_of_nonneg_left (gaussian_pure hL ht hu hφ ha v) (mass_nonneg (ψ i))]
    linarith only [he,ih]

end Nematic
