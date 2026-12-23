module

public import Nematic.Harmonic

/-!
# Detection of the zero mode by all nonempty finite windows
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace Nematic


namespace Spectral
variable {ω : State} {S M : Functional}

@[simp] theorem cs_one (x : Cell) : cs x 1 = 1 := by simp [cs,plane]

theorem smooth_strict (k : Zone) (h : k ≠ 1) : smooth k < 1 := by
  by_contra! he
  change 1 ≤ (1/2:ℝ) * (1+gamma k) at he
  rw [gamma_eval] at he
  have ha (a : Bool) : plane k (step a) = 1 := by
    have hr : cs (step a) k = 1 := by
      have h₁ := le_trans (le_abs_self _) (cs_bound (step false) k)
      have h₂ := le_trans (le_abs_self _) (cs_bound (step true) k)
      cases a <;> linarith
    have hi : sn (step a) k = 0 := by nlinarith [pythagoras (step a) k]
    exact Subtype.ext (Complex.ext hr hi)
  exact h (Prod.ext (by simpa [plane,step] using ha false) (by simpa [plane,step] using ha true))

def aperture (F : Finset Cell) : Symbol :=
  ((F.card:ℝ)^2)⁻¹ • poly F (fun _ => 1)

theorem aperture_nn (F : Finset Cell) (k : Zone) : 0 ≤ aperture F k := by
  have he (a : Cell → ℝ) : kernelForm F (fun _ => 1) a a = (∑ i ∈ F, a i)^2 := by
    simp [kernelForm,sq,Finset.sum_mul,Finset.mul_sum]
    rw [Finset.sum_comm]
  rw [aperture,ContinuousMap.smul_apply,smul_eq_mul,poly_eval,he,he]
  positivity

theorem aperture_one {F : Finset Cell} (hF : F.Nonempty) : aperture F 1 = 1 := by
  have hp : 0 < (F.card:ℝ) := by exact_mod_cast hF.card_pos
  simp only [aperture,ContinuousMap.smul_apply,smul_eq_mul,poly,ContinuousMap.sum_apply,
    cs_one,Finset.sum_const,nsmul_eq_mul,mul_one]
  rw [← sq,inv_mul_cancel₀ (pow_ne_zero 2 hp.ne')]

theorem aperture_window (h : TI ω) (hs : Spectrum (qCorr ω 0) S) (F : Finset Cell) :
    S (aperture F) = window ω F / 20 := by
  simp only [aperture,poly,one_smul,map_smul,map_sum,smul_eq_mul,hs.coeff,← h.qdiff,
    qCorr_def,← Finset.sum_div,window]
  rw [Finset.sum_comm]
  ring

theorem smooth_tail {W A : Symbol} (hm : W 1 ≤ A 1) {ε : ℝ} (he : 0 < ε) :
    ∃ n : ℕ, ∀ k : Zone, smooth k ^ n * (W k - A k) < ε := by
  let U (n : ℕ) := {k : Zone | smooth k ^ n * (W k - A k) < ε}
  have ho (i : ℕ) : IsOpen (U i) :=
    isOpen_lt (by fun_prop : Continuous (fun k => smooth k ^ i * (W k - A k)))
      continuous_const
  have hc : Set.univ ⊆ ⋃ i, U i := by
    intro k _
    apply Set.mem_iUnion.mpr
    by_cases h : k = 1
    · exact ⟨0,by change _ < _; rw [h,pow_zero,one_mul]; linarith⟩
    · have ht := (tendsto_pow_atTop_nhds_zero_of_lt_one (smooth_range k).1
        (smooth_strict k h)).mul_const (W k-A k)
      rw [zero_mul] at ht
      exact (ht.eventually (gt_mem_nhds he)).exists
  have hd : Monotone U := by
    intro n m h k hk
    change smooth k ^ n * (W k - A k) < ε at hk
    change smooth k ^ m * (W k - A k) < ε
    obtain ⟨ha,hb⟩ := smooth_range k
    rcases le_total (W k) (A k) with hl|hl
    · exact lt_of_le_of_lt (mul_nonpos_of_nonneg_of_nonpos (pow_nonneg ha m)
        (sub_nonpos.mpr hl)) he
    · exact lt_of_le_of_lt (mul_le_mul_of_nonneg_right
        (pow_le_pow_of_le_one ha hb h) (sub_nonneg.mpr hl)) hk
  obtain ⟨n,hn⟩ := isCompact_univ.elim_directed_cover U ho hc hd.directed_le
  exact ⟨n,fun k => hn (Set.mem_univ k)⟩

theorem zero_mode (h : TI ω) (hs : Spectrum (qCorr ω 0) S) (hm : Spectrum (stiffness ω) M)
    {W : Symbol} (ht : Trig W) (hw : W 1 ≤ 1) {B : ℝ}
    (hb : ∀ n, M (highPass n * W) ≤ B) :
    20 * (S W - B) ≤ bragg ω := by
  refine le_csInf ⟨_,{0},Finset.singleton_nonempty _,rfl⟩ ?_
  rintro _ ⟨F,hF,rfl⟩
  by_contra! hn
  let ε := S W - B - window ω F / 20
  have he : 0 < ε := by unfold ε; linarith
  obtain ⟨n,hh⟩ := smooth_tail (show W 1 ≤ aperture F 1 by rw [aperture_one hF]; exact hw) he
  have hh' := hs.inc (smooth^n*W) (aperture F + ε • (1:Symbol)) fun k => by
    change smooth k ^ n * W k ≤ aperture F k + ε * 1
    have ha := pow_le_one₀ (smooth_range k).1 (smooth_range k).2 (n:=n)
    nlinarith only [hh k,mul_le_mul_of_nonneg_right ha (aperture_nn F k)]
  rw [map_add,aperture_window h hs,map_smul,smul_eq_mul,hs.one h.1] at hh'
  specialize hb n
  rw [extract hs hm ht] at hb
  unfold ε at hh'
  linarith

end Spectral
end Nematic
