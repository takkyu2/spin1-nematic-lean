module

public import Nematic.Weak

/-!
# Sum and difference of the two outcomes, including the energy cost
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace Nematic


open Matrix

variable {X : Type} [Fintype X] {J K : ℝ} {E : Bonds X} {m : Table X} {A : Mat}

def source (E : Bonds X) (A : Mat) (v : X → ℝ) : Op X :=
  ∑ e ∈ E, ((v e.1 - v e.2 : ℝ) : ℂ) • (put e.1 A - put e.2 A)

def dirichlet (E : Bonds X) (v : X → ℝ) :=
  ∑ e ∈ E, (v e.1 - v e.2)^2

theorem payment (h : Rep m) (E : Bonds X) (A : Mat) (v : X → ℝ) (t : ℝ) :
    fieldPay E m A (fun x => t * v x) =
    t * (moment m (source E A v)).re - t^2/2 * rSize A * dirichlet E v * (m []).re := by
  simp only [fieldPay,offset,source,dirichlet,moment_sum,Complex.re_sum,
    Finset.mul_sum,Finset.sum_mul,← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun e _ => ?_
  rw [moment_smul,moment_sub,Complex.re_ofReal_mul,Complex.sub_re,
    ← mSite_eq h,← mSite_eq h]
  ring

theorem Rep.after (h : Rep m) (W : Op X) : Rep (Nematic.post m W) := h.post _

namespace Weak
theorem energy (h : Rep m) (he : Simple E) (J K : ℝ) (U V : Op X) :
    score J K E (post m (arm U V true)) + score J K E (post m (arm U V false)) =
    -(moment m (act U (hamiltonian J K E) + act V (hamiltonian J K E))).re := by
  rw [score_eq J K he _ (h.after _),score_eq J K he _ (h.after _),post_eval,post_eval,
    ← neg_add,← Complex.add_re,← moment_add,arms]

theorem response (h : Rep m) (E : Bonds X) (A : Mat) (v : X → ℝ) (t : ℝ) (Q : Op X) :
    let D := instrument Q (fun x => t * v x)
    fieldPay E (post m (D.k true)) A (D.v true) +
    fieldPay E (post m (D.k false)) A (D.v false) =
      t * (moment m (cross (left Q) (right Q) (source E A v))).re -
      t^2/2 * rSize A * dirichlet E v * (m []).re := by
  let D := instrument Q (fun x => t * v x)
  have hl : D.v true = fun x => t * v x := rfl
  have hr : D.v false = fun x => -t * v x := by funext x; simp [D,instrument]
  change fieldPay E (post m (D.k true)) A (D.v true) +
    fieldPay E (post m (D.k false)) A (D.v false) = _
  rw [hl,hr,payment (h.after _),payment (h.after _),post_eval,post_eval,
    ← contrast,moment_sub,Complex.sub_re]
  have hw : (post m (D.k true) []).re + (post m (D.k false) []).re = (m []).re :=
    congrArg Complex.re (D.weight h)
  rw [← hw]
  simp only [D,instrument]
  ring

theorem profit_eq (h : Rep m) (he : Simple E) (J K : ℝ) (A : Mat) (v : X → ℝ)
    (t : ℝ) (Q : Op X) :
    let H := hamiltonian J K E
    (instrument Q (fun x => t * v x)).profit J K E m A =
      -(moment m (act (left Q) H + act (right Q) H - H)).re +
      K * (t * (moment m (cross (left Q) (right Q) (source E A v))).re -
        t^2/2 * rSize A * dirichlet E v * (m []).re) := by
  let D := instrument Q (fun x => t * v x)
  have hs : score J K E (post m (D.k true)) + score J K E (post m (D.k false)) =
      -(moment m (act (left Q) (hamiltonian J K E) + act (right Q) (hamiltonian J K E))).re :=
    energy h he J K _ _
  have hr := response h E A v t Q
  dsimp only at hr ⊢
  rw [Instrument.profit,income_eq,income_eq,score_eq J K he m h,moment_sub,Complex.sub_re]
  unfold D at hs
  linarith only [hs,congrArg (K * ·) hr]

end Weak
end Nematic
