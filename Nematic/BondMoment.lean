module

public import Nematic.Correlation

/-!
# Evaluating the first moment in terms of the two static correlations
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace Nematic


open Matrix
variable {X : Type} [Fintype X] {x y : X} {m : Table X} {E : Bonds X}

def bondMoment (J K : ℝ) (m : Table X) (f : X → ℝ) (x y : X) :=
  -J * (qCorr m x y - dCorr m x y) * (f x - f y)^2 +
  (K+J) * (qCorr m x y + dCorr m x y) * (f x + f y)^2

theorem exchange_eval (h : m ∈ ensembles X) (x y : X) :
    (moment m (exchangeLoss (swapOp x y) (pairOp x y))).re =
      -30 * (qCorr m x y - dCorr m x y) ∧
    (moment m (exchangeLoss (pairOp x y) (swapOp x y))).re =
      -30 * (qCorr m x y + dCorr m x y) := by
  have hr := ensemble_family h
  simp only [qCorr_eq hr,dCorr,exchangeLoss,transMean,repaintMean,pairOp,swapOp,
    moment_sub,moment_add,moment_smul,moment_sum,moment_one hr,moment_units hr,
    ensemble_empty h,Complex.sub_re,Complex.mul_re,Complex.add_re,Complex.re_sum]
  norm_num
  constructor <;> ring

theorem frame_bond (h : m ∈ ensembles X) (hne : x ≠ y) (J K : ℝ) (f : X → ℝ) :
    (∑ a, ∑ b, (moment m (excitation (smear f (quad a b))
      ((J:ℂ) • dotSpin x y - (K:ℂ) • dotSpin x y ^ 2))).re) =
      30 * bondMoment J K m f x y := by
  have he := congrArg (fun B => (moment m B).re) (excitation_edge hne J K f)
  simp only [moment_sum,Complex.re_sum,moment_sub,Complex.sub_re,moment_smul,
    Complex.re_ofReal_mul,(exchange_eval h x y).1,(exchange_eval h x y).2] at he
  rw [he,bondMoment]
  ring

theorem excitation_sum {ι : Type} (F : Op X) (s : Finset ι) (H : ι → Op X) :
    excitation F (∑ i ∈ s, H i) = ∑ i ∈ s, excitation F (H i) := by
  simp only [excitation,Finset.mul_sum,Finset.sum_mul,smul_add,Finset.smul_sum,
    Finset.sum_add_distrib,Finset.sum_sub_distrib]

theorem frame_total (h : m ∈ ensembles X) (he : Simple E) (J K : ℝ) (f : X → ℝ) :
    (∑ a, ∑ b, (moment m (excitation (smear f (quad a b)) (hamiltonian J K E))).re) =
    30 * ∑ e ∈ E, bondMoment J K m f e.1 e.2 := by
  simp only [hamiltonian,excitation_sum,moment_sum,Complex.re_sum]
  simp_rw [Finset.sum_comm (s := (Finset.univ : Finset C)) (t := E)]
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun e he' => frame_bond h (he e he').1 J K f

theorem smear_source (h : Rep m) (E : Bonds X) (f v : X → ℝ) (A : Mat) :
    (moment m (smear f A * source E A v)).re =
    ∑ e ∈ E, (v e.1 - v e.2) * ∑ x, f x *
      ((two m x e.1 A A).re - (two m x e.2 A A).re) := by
  simp only [source,Finset.mul_sum,Matrix.mul_smul,moment_sum,moment_smul,
    Complex.re_sum,Complex.re_ofReal_mul]
  apply Finset.sum_congr rfl
  intro e _
  simp only [smear,Finset.sum_mul,Matrix.smul_mul,Matrix.mul_sub,moment_sum,
    moment_smul,moment_sub,put_pair m h,Complex.re_sum,Complex.re_ofReal_mul,Complex.sub_re]
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => by ring

theorem source_herm (E : Bonds X) (v : X → ℝ) {A : Mat} (ha : Aᴴ = A) :
    (source E A v)ᴴ = source E A v := by
  simp only [source,conjTranspose_sum,conjTranspose_smul,Complex.star_def,Complex.conj_ofReal,
    conjTranspose_sub,put_adj,ha]

def responseForm (E : Bonds X) (m : Table X) (f v : X → ℝ) :=
  ∑ e ∈ E, (v e.1 - v e.2) * ∑ x, f x * (qCorr m x e.1 - qCorr m x e.2)

theorem frame_source (h : Rep m) (E : Bonds X) (f v : X → ℝ) :
    (∑ a, ∑ b, (moment m ((smear f (quad a b))ᴴ * source E (quad a b) v +
      source E (quad a b) v * smear f (quad a b))).re) = 40 * responseForm E m f v := by
  have he (A : Mat) (ha : Aᴴ = A) :
      (moment m ((smear f A)ᴴ * source E A v + source E A v * smear f A)).re =
      2*(moment m (smear f A * source E A v)).re := by
    have he := congrArg Complex.re (h.adj (smear f A * source E A v))
    simp only [conjTranspose_mul,smear_herm _ ha,source_herm _ _ ha,Complex.conj_re] at he
    rw [moment_add,Complex.add_re,smear_herm _ ha,he,two_mul]
  simp only [fun a b => he _ (quad_hermitian a b),smear_source h,← Finset.mul_sum]
  simp_rw [Finset.sum_comm (s := (Finset.univ : Finset C)) (t := E)]
  rw [responseForm,Finset.mul_sum,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro e _
  simp only [← Finset.mul_sum]
  simp_rw [Finset.sum_comm (s := (Finset.univ : Finset C)) (t := (Finset.univ : Finset X))]
  simp only [Finset.sum_sub_distrib,← Finset.mul_sum,qCorr]
  simp only [Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => by ring

end Nematic
