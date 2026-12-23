module

public import Nematic.Excitation

/-!
# The normalized tensor and the two bond correlations
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace Nematic


open Matrix
variable {X : Type} {x y : X} {m : Table X} {ω : State}

def transMean (m : Table X) (x y : X) : ℝ :=
  ∑ a : C, ∑ b : C, (m [(x,a,b),(y,b,a)]).re
def repaintMean (m : Table X) (x y : X) : ℝ :=
  ∑ a : C, ∑ b : C, (m [(x,a,b),(y,a,b)]).re
def qCorr (m : Table X) (x y : X) : ℝ :=
  (∑ a, ∑ b, (two m x y (quad a b) (quad a b)).re) / 20
def dCorr (m : Table X) (x y : X) : ℝ := (repaintMean m x y - transMean m x y) / 6

theorem qCorr_def (ω : State) (x y : Cell) : qCorr ω x y = tensor ω x y / 20 := rfl

theorem qCorr_eq [Fintype X] (h : Rep m) (x y : X) :
    qCorr m x y = (transMean m x y + repaintMean m x y)/10 - (m []).re/15 := by
  have he := congrArg (fun H => (moment m H).re) (quad_pair x y)
  simp only [moment_sum,Complex.re_sum,put_pair m h,moment_sub,moment_smul,moment_one h,
    Complex.sub_re,Complex.mul_re,swapOp,pairOp,moment_add,moment_units h,Complex.add_re] at he
  norm_num at he
  unfold qCorr transMean repaintMean
  linarith only [he]

theorem qCorr_local (h : Local m) (x y : X) :
    qCorr m x y = (transMean m x y + repaintMean m x y)/10 - 1/15 := by
  let S : Finset X := {x,y}
  have hx : x ∈ S := by simp [S]
  have hy : y ∈ S := by simp [S]
  have he := qCorr_eq (h.rep (inPatch S)) ⟨x,hx⟩ ⟨y,hy⟩
  rw [show pull (inPatch S) m [] = 1 from h.unit,Complex.one_re] at he
  exact he

theorem qCorr_diag (h : Local m) (x : X) : qCorr m x x = 1/3 := by
  have he (Y : Type) [Fintype Y] (n : Table Y) (hn : n ∈ ensembles Y) (z : Y) :
      qCorr n z z = 1/3 := by
    have hr := ensemble_family hn
    have he := moment_one hr
    rw [ensemble_empty hn] at he
    have ht : transMean n z z = 3 := by
      have hh := congrArg (fun H => (moment n H).re)
        (show swapOp z z = (3:ℂ) • (1 : Op Y) by
          simp only [swapOp,units_mul,ite_true,Finset.sum_const,Finset.card_univ,
            show Fintype.card C = 3 from rfl,← Finset.smul_sum,units_sum]
          module)
      simp only [swapOp,moment_sum,Complex.re_sum,moment_units hr,moment_smul,he] at hh
      norm_num at hh
      exact hh
    have hp : repaintMean n z z = 1 := by
      have hh := congrArg (fun H => (moment n H).re)
        (show pairOp z z = 1 by simp [pairOp,units_mul,units_sum])
      simp only [pairOp,moment_sum,Complex.re_sum,moment_units hr,he,Complex.one_re] at hh
      exact hh
    rw [qCorr_eq hr,ht,hp,ensemble_empty hn,Complex.one_re]
    norm_num
  exact he _ _ (h _ (inPatch {x})) ⟨x,by simp⟩

theorem qCorr_symm [Fintype X] (h : Rep m) (x y : X) : qCorr m x y = qCorr m y x := by
  have he (A : Mat) (_ha : Aᴴ = A) : two m x y A A = two m y x A A := by
    rw [← put_pair m h,← put_pair m h,(site_self x y A).eq]
  simp only [qCorr,fun a b => he _ (quad_hermitian a b)]

theorem TI.qdiff (h : TI ω) (x y : Cell) : qCorr ω x y = qCorr ω 0 (y-x) := by
  rw [qCorr_def,qCorr_def,h.tensor_diff]

theorem TI.ddiff (h : TI ω) (x y : Cell) : dCorr ω x y = dCorr ω 0 (y-x) := by
  have he (w : Word Cell) := h.2 x w
  have ha (a b : Ind) : ω [(x,a),(y,b)] = ω [(0,a),(y-x,b)] := by
    simpa [relabel] using he [(0,a),(y-x,b)]
  simp only [dCorr,transMean,repaintMean,ha]

theorem gain_corr (h : Local m) (J K : ℝ) (x y : X) :
    gain J K m x y = K * (4/3 + 5 * qCorr m x y) + 3*(K+2*J)*dCorr m x y := by
  simp only [gain,h.unit,Complex.one_re,Finset.sum_add_distrib,← Finset.mul_sum,qCorr_local h,
    transMean,repaintMean,dCorr]
  ring

end Nematic
