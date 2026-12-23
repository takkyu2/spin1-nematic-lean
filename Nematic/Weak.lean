module

public import Nematic.Placement

/-!
# Exactly normalized rational weak measurements
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace Nematic


open Matrix
open scoped ComplexOrder
namespace Weak
variable {X : Type} [Fintype X]

def rootHalf : ℂ := (1 + Complex.I) / 2

theorem rootHalf_sq : rootHalf * star rootHalf = (1/2 : ℂ) := by
  rw [Complex.star_def]
  norm_num [rootHalf,map_ofNat]
  linear_combination (-1 / 4 : ℂ) * Complex.I_sq

def arm (U V : Op X) (b : Bool) : Op X :=
  rootHalf • (if b then U+V else U-V)

def cross (U V B : Op X) : Op X := Uᴴ * B * V + Vᴴ * B * U

theorem act_scaled (U B : Op X) :
    act (rootHalf • U) B = (1/2 : ℂ) • act U B := by
  simp only [act,conjTranspose_smul,Matrix.smul_mul,Matrix.mul_smul,smul_smul,rootHalf_sq]

omit [Fintype X] in
theorem half_pair (B : Op X) : (1/2 : ℂ) • (B+B) = B := by
  rw [← two_smul ℂ B,smul_smul,one_div,inv_mul_cancel₀ (by norm_num),one_smul]

theorem arms (U V B : Op X) :
    act (arm U V true) B + act (arm U V false) B = act U B + act V B := by
  simp only [arm,ite_true,Bool.false_eq_true,ite_false,act_scaled,← smul_add]
  apply Eq.trans _ (half_pair _)
  congr 1
  simp only [act,conjTranspose_add,conjTranspose_sub]
  noncomm_ring

theorem contrast (U V B : Op X) :
    act (arm U V true) B - act (arm U V false) B = cross U V B := by
  simp only [arm,ite_true,Bool.false_eq_true,ite_false,act_scaled,← smul_sub]
  apply Eq.trans _ (half_pair _)
  congr 1
  simp only [act,cross,conjTranspose_add,conjTranspose_sub]
  noncomm_ring

def denom (Q : Op X) := 1 + Qᴴ * Q
def left (Q : Op X) := (1 - Qᴴ * Q) * (denom Q)⁻¹
def right (Q : Op X) := (Q + Q) * (denom Q)⁻¹

theorem regular (Q : Op X) : IsUnit (denom Q).det :=
  (Matrix.isUnit_iff_isUnit_det _).mp
    (PosDef.one.add_posSemidef (posSemidef_conjTranspose_mul_self Q)).isUnit

theorem valid (Q : Op X) :
    (arm (left Q) (right Q) true)ᴴ * arm (left Q) (right Q) true +
    (arm (left Q) (right Q) false)ᴴ * arm (left Q) (right Q) false = 1 := by
  have he : act (1 - Qᴴ * Q) 1 + act (Q+Q) 1 = act (denom Q) 1 := by
    simp only [act,denom,conjTranspose_sub,conjTranspose_one,conjTranspose_mul,
      conjTranspose_conjTranspose,conjTranspose_add]
    noncomm_ring
  have hu := arms (left Q) (right Q) 1
  rw [left,right,act_comp,act_comp,← act_add,he,← act_comp,Matrix.mul_nonsing_inv _ (regular Q)] at hu
  simpa only [act,left,right,Matrix.mul_one,conjTranspose_one] using hu

def instrument (Q : Op X) (w : X → ℝ) : Instrument X where
  k := arm (left Q) (right Q)
  v b x := if b then w x else - w x
  complete := valid Q

theorem inv_comm {A B : Op X} (ha : IsUnit A.det) (h : Commute A B) : Commute A⁻¹ B := by
  have hh := congrArg (fun T => A⁻¹ * T * A⁻¹) h.eq
  simp only [← Matrix.mul_assoc,Matrix.nonsing_inv_mul A ha,one_mul,
    Matrix.mul_nonsing_inv_cancel_right _ _ ha] at hh
  exact hh.symm

theorem instrument_quiet {Q : Op X} {w : X → ℝ} {x : X} (hw : w x = 0)
    (hq : ∀ i, Commute Q (unitOp x i)) :
    (instrument Q w).Quiet x := by
  refine fun b => ⟨by simp [instrument,hw],fun i => ?_⟩
  have ha : Commute Qᴴ (unitOp x i) := by
    have he := congrArg Matrix.conjTranspose (hq i.swap).eq
    simp only [conjTranspose_mul,unitOp_adj,Prod.swap_swap] at he
    exact he.symm
  have hh := ha.mul_left (hq i)
  have hi := inv_comm (regular Q) ((Commute.one_left _).add_left hh)
  have hl := ((Commute.one_left _).sub_left hh).mul_left hi
  have hr := ((hq i).add_left (hq i)).mul_left hi
  cases b
  · exact (hl.sub_left hr).smul_left rootHalf
  · exact (hl.add_left hr).smul_left rootHalf

theorem inv_continuous (Q : Op X) : ContinuousAt Inv.inv (denom Q) := by
  apply continuousAt_matrix_inv
  rw [Ring.inverse_eq_inv']
  exact continuousAt_inv₀ (regular Q).ne_zero

end Weak
end Nematic
