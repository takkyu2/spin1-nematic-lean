module

public import Nematic.Splitting
public import Nematic.Thermodynamics
public import Mathlib.Algebra.QuadraticDiscriminant

/-!
# The shifted energy form and local unitary cost
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace Nematic


open scoped ComplexOrder

variable {X : Type} [Fintype X] {J K : ℝ} {E : Bonds X} {g m : Table X} {H : Op X}

def post (m : Table X) (A : Op X) : Table X := fun w => moment m (act A (wordOp w))

theorem post_eval (m : Table X) (A B : Op X) :
    moment (post m A) B = moment m (act A B) := by
  conv_rhs => rw [matrix_expansion B]
  simp only [act_sum,act_smul,moment_sum,moment_smul]
  rfl

theorem post_comp (m : Table X) (A B : Op X) :
    post (post m A) B = post m (B*A) := by
  funext w
  unfold post
  exact (post_eval m A (act B (wordOp w))).trans (congrArg _ (act_comp _ _ _).symm)

theorem post_normal (h : m ∈ ensembles X) {A : Op X} (ha : IsGate A) :
    post m A ∈ ensembles X :=
  ((show Rep m from ensemble_family h).post A).normal
    (by change moment m (act A 1) = 1; rw [ha.one,moment_one (ensemble_family h),ensemble_empty h])

theorem Rep.weight (h : Rep m) : m [] = ((m []).re : ℂ) ∧ 0 ≤ (m []).re := by
  obtain ⟨ψ,rfl⟩ := h
  simp only [family_empty,Complex.ofReal_re,true_and]
  exact Finset.sum_nonneg fun _ _ => mass_nonneg _

theorem Rep.abs_bound (h : Rep m) (w : Word X) : ‖m w‖ ≤ (m []).re := by
  obtain ⟨ψ,rfl⟩ := h
  rw [family_apply,family_empty,Complex.ofReal_re]
  exact (norm_sum_le _ _).trans (Finset.sum_le_sum fun _ _ => moment_bound _ _)

theorem Rep.normalize (h : Rep m) (hp : 0 < (m []).re) : (m []).re⁻¹ • m ∈ ensembles X := by
  apply (h.scale (inv_nonneg.mpr hp.le)).normal
  have he := h.weight.1
  simp only [Pi.smul_apply,Complex.real_smul,Complex.ofReal_inv]
  exact (congrArg ((↑(m []).re : ℂ)⁻¹ * ·) he).trans
    (inv_mul_cancel₀ (Complex.ofReal_ne_zero.mpr hp.ne'))

def form (m : Table X) (H A B : Op X) := (moment m (Aᴴ * H * B)).re

theorem form_nn (h : Rep m) (hh : H.PosSemidef) (A : Op X) : 0 ≤ form m H A A := by
  obtain ⟨ψ,rfl⟩ := h
  simp only [form,moment_family,Complex.re_sum,← ev_post]
  exact Finset.sum_nonneg fun i _ => (Complex.nonneg_iff.mp
    (show 0 ≤ ev (A *ᵥ ψ i) H from hh.dotProduct_mulVec_nonneg _)).1

theorem form_symm (h : Rep m) (hh : H.IsHermitian) (A B : Op X) :
    form m H A B = form m H B A := by
  have he := congrArg Complex.re (h.adj (Bᴴ * H * A))
  simpa only [Matrix.conjTranspose_mul,Matrix.conjTranspose_conjTranspose,hh.eq,mul_assoc,
    Complex.conj_re,form] using he

theorem form_linear (h : Rep m) (hh : H.IsHermitian) (A B : Op X) (a b : ℝ) :
    form m H ((a : ℂ) • A + (b : ℂ) • B) ((a : ℂ) • A + (b : ℂ) • B) =
    a^2 * form m H A A + b^2 * form m H B B + 2*a*b*form m H A B := by
  have he := form_symm h hh B A
  unfold form at *
  simp only [Matrix.conjTranspose_add,Matrix.conjTranspose_smul,Complex.star_def,Complex.conj_ofReal,
    add_mul,mul_add,smul_mul_assoc,mul_smul_comm,moment_add,moment_smul,
    Complex.add_re,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero,he]
  ring

theorem form_sum_le (h : Rep m) (hh : H.PosSemidef) (A B : Op X) (a b : ℝ) :
    form m H ((a : ℂ) • A + (b : ℂ) • B) ((a : ℂ) • A + (b : ℂ) • B) ≤
    2*a^2 * form m H A A + 2*b^2 * form m H B B := by
  have he := form_nn h hh ((a : ℂ) • A + ((-b : ℝ) : ℂ) • B)
  rw [form_linear h hh.isHermitian] at he ⊢
  linarith

theorem form_cs (h : Rep m) (hh : H.PosSemidef) (A B : Op X) :
    form m H A B ≤ Real.sqrt (form m H A A * form m H B B) := by
  have hp (x : ℝ) : 0 ≤ form m H A A * (x*x) + (2 * form m H A B) * x + form m H B B := by
    have he := form_nn h hh ((x : ℂ) • A + ((1 : ℝ) : ℂ) • B)
    rw [form_linear h hh.isHermitian] at he
    linarith
  have hd := discrim_le_zero hp
  unfold discrim at hd
  exact Real.le_sqrt_of_sq_le (by linarith)

theorem form_gap (he : Simple E) (h : Rep m) (J K : ℝ) (g : Table X) (A : Op X) :
    form m (gapOp J K E g) A A =
    score J K E g * (post m A []).re - score J K E (post m A) := by
  rw [← gap_moment J K he g (show Rep (post m A) from h.post A),post_eval]
  rfl

theorem form_gate (he : Simple E) (h : m ∈ ensembles X) (J K : ℝ) (g : Table X)
    {A : Op X} (ha : IsGate A) :
    form m (gapOp J K E g) A A = score J K E g - score J K E (post m A) := by
  rw [form_gap he (ensemble_family h),ensemble_empty (post_normal h ha),Complex.one_re,mul_one]

theorem form_one (he : Simple E) (h : m ∈ ensembles X) (J K : ℝ) (g : Table X) :
    form m (gapOp J K E g) 1 1 = score J K E g - score J K E m := by
  simp only [form,Matrix.conjTranspose_one,one_mul,mul_one,
    gap_moment J K he _ (ensemble_family h),ensemble_empty h,Complex.one_re]

theorem Mirror.gate {A : Mat} (ha : Mirror A) (x : X) : IsGate (put x A) := by
  rw [IsGate,put_adj,ha.1,← put_mul,ha.2,put_one]

theorem gate_score (h : m ∈ ensembles X) (J K : ℝ) (E : Bonds X) {A : Mat} {x : X}
    (ha : IsGate (put x A)) (d : ℕ) (hd : (incident E x).card ≤ d) :
    score J K E m - score J K E (post m (put x A)) ≤ d * (2 * bondBound J K) := by
  let n := post m (put x A)
  have hn := post_normal h ha
  have he (y : X) (hy : y ≠ x) (i : Ind) :
      Commute (unitOp y i) (put x A) := by
    apply Commute.sum_right
    exact fun j _ => Commute.smul_right (unitOp_commute hy i j) _
  have hf (y z : X) (hy : y ≠ x) (hz : z ≠ x) (i j : Ind) :
      n [(y,i),(z,j)] = m [(y,i),(z,j)] := by
    have hh : Commute (wordOp [(y,i),(z,j)]) (put x A) := by
      simpa using (he _ hy i).mul_left (he _ hz j)
    unfold n post
    rw [ha.fixed hh,(show Rep m from ensemble_family h).word]
  rw [score,score,← Finset.sum_sub_distrib]
  calc
    _ ≤ ∑ e ∈ E, if e.1 = x ∨ e.2 = x then 2 * bondBound J K else 0 := by
      refine Finset.sum_le_sum fun e _ => ?_
      split
      · linarith only [(abs_le.mp (gain_bound (ensemble_bound h) J K e.1 e.2)).2,
          (abs_le.mp (gain_bound (ensemble_bound hn) J K e.1 e.2)).1]
      · next hne =>
        have hf' := hf _ _ (not_or.mp hne).1 (not_or.mp hne).2
        change gain J K m _ _ - gain J K n _ _ ≤ 0
        simp only [gain,ensemble_empty h,show n [] = 1 from ensemble_empty hn,hf',sub_self,le_refl]
    _ ≤ _ := by
      rw [← Finset.sum_filter,Finset.sum_const,nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hd) (mul_nonneg (by norm_num) (bound_nonneg _ _))

end Nematic
