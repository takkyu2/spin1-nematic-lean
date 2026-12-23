module

public import Nematic.Values
public import Nematic.Selected

/-!
# The compact set of normalized local tests on a remote matrix
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace Nematic


namespace Probe
variable {V X : Type} [Fintype X] {ω : Table V} {U : Ultrafilter V} {M N : Joint V}

/-- Keep the local test fixed when varying the remote indices. -/
def view (M : Joint V) (f : X ↪ V) (D : Op X) : Joint V := fun _ => tested M f D

def samples (M : Joint V) : Set (Joint V) := {N | N [] [] = 1 ∧
  ∃ (X : Type) (h : Fintype X) (f : X ↪ V) (D : Op X), N = @view V X h M f D}

def hull (M : Joint V) := closedConvexHull ℝ (samples M)

theorem norm_axis {p : ℝ} {n : C → ℝ} (hp : p ∈ Set.Icc (0:ℝ) 1)
    (hn : (∑ i, n i ^ 2) = 1) (i : Ind) : ‖axis p n i‖ ≤ 1 := by
  have hb (a : C) : |n a| ≤ 1 := by
    have hz : n a ^ 2 ≤ 1 := hn ▸ Finset.single_le_sum
      (f:=fun j => n j ^ 2) (fun j _ => sq_nonneg _) (Finset.mem_univ a)
    exact abs_le.mpr ⟨by nlinarith only [hz],by nlinarith only [hz]⟩
  rw [axis,Complex.norm_real,Real.norm_eq_abs]
  apply (abs_add_le _ _).trans
  rw [abs_mul,abs_mul,abs_of_nonneg hp.1]
  have hu : p * |n i.1| * |n i.2| ≤ p := by
    simpa using mul_le_mul (mul_le_mul_of_nonneg_left (hb i.1) hp.1)
      (hb i.2) (abs_nonneg _) (by simpa using hp.1 : 0 ≤ p*1)
  split
  · rw [abs_of_nonneg (by linarith [hp.2] : 0 ≤ (1-p)/3)]
    linarith [hp.2]
  · rw [abs_zero,zero_add]
    exact hu.trans hp.2

theorem tested_le (h : Uniaxial M) (f : X ↪ V) (D : Op X) (l : List Ind) :
    ‖tested M f D l‖ ≤ (tested M f D []).re := by
  have hc := continuous_tested f D
  refine closedConvexHull_min (t := {P : Joint V |
    ‖tested P f D l‖ ≤ (tested P f D []).re}) ?_ ?_
    (isClosed_le ((continuous_apply l).comp hc).norm
      (Complex.continuous_re.comp ((continuous_apply []).comp hc))) h
  · rintro P ⟨η,p,n,hη,hp,hn,he⟩
    obtain ⟨z,hz,hu⟩ := on_axis η hη p n he f D
    have hb : ‖(l.map (axis p n)).prod‖ ≤ 1 := by
      induction l with
      | nil => simp
      | cons i l ih =>
        rw [List.map_cons,List.prod_cons,norm_mul]
        exact (mul_le_mul (norm_axis hp hn i) ih (norm_nonneg _) zero_le_one).trans (by simp)
    simp only [Set.mem_ofPred_eq,hu,List.map_nil,List.prod_nil,mul_one,Complex.ofReal_re,
      norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hz]
    exact (mul_le_mul_of_nonneg_left hb hz).trans (le_of_eq (mul_one _))
  intro P hP Q hQ a b ha hb _
  simp only [Set.mem_ofPred_eq,tested_mix,Pi.add_apply,Pi.smul_apply,Complex.add_re] at *
  apply (norm_add_le _ _).trans
  rw [norm_smul,norm_smul,Real.norm_eq_abs,Real.norm_eq_abs,abs_of_nonneg ha,abs_of_nonneg hb]
  simp only [Complex.real_smul,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero]
  exact add_le_add (mul_le_mul_of_nonneg_left hP ha) (mul_le_mul_of_nonneg_left hQ hb)

theorem unit (h : N ∈ hull M) : N [] [] = 1 := by
  refine closedConvexHull_min (s := samples M) (t := {P : Joint V | P [] [] = 1}) (fun _ hx => hx.1)
    ?_ (isClosed_eq (by fun_prop) continuous_const) h
  intro P hP Q hQ a b _ _ hab
  change a • P [] [] + b • Q [] [] = 1
  rw [show P [] [] = 1 from hP,show Q [] [] = 1 from hQ,← add_smul,hab,one_smul]

theorem bound (h : Uniaxial M) (hn : N ∈ hull M) (w : Word V) (l : List Ind) :
    ‖N w l‖ ≤ 1 := by
  refine closedConvexHull_min (t := {P : Joint V | ‖P w l‖ ≤ 1}) ?_ ?_
    (isClosed_le (by fun_prop) continuous_const) hn
  · rintro P ⟨he,X,hX,f,D,rfl⟩
    change tested M f D [] = 1 at he
    exact (tested_le h f D l).trans_eq (by rw [he,Complex.one_re])
  intro P hP Q hQ a b ha hb hab
  change ‖a • P w l + b • Q w l‖ ≤ 1
  apply (norm_add_le _ _).trans
  rw [norm_smul,norm_smul,Real.norm_eq_abs,Real.norm_eq_abs,abs_of_nonneg ha,abs_of_nonneg hb]
  exact (add_le_add (mul_le_mul_of_nonneg_left (show ‖P w l‖ ≤ 1 from hP) ha)
    (mul_le_mul_of_nonneg_left (show ‖Q w l‖ ≤ 1 from hQ) hb)).trans_eq (by simpa using hab)

theorem compact (h : Uniaxial M) : IsCompact (hull M) := by
  apply (isCompact_univ_pi (fun _ : Word V => isCompact_univ_pi
    (fun _ : List Ind => isCompact_closedBall (0 : ℂ) 1))).of_isClosed_subset
      isClosed_closedConvexHull
  intro N hn w _ l _
  simpa using bound h hn w l

theorem at_zero (f : X ↪ V) (D : Op X) :
    tested (remote U ω) f D [] = moment (fun w => ω (relabel f w)) (Dᴴ * D) := by
  simp only [tested,remote,moment,matrixWord,matrixList,letter]

theorem inhabited_hull (h : Local ω) (U : Ultrafilter V) : (hull (remote U ω)).Nonempty := by
  let f : Empty ↪ V := ⟨Empty.elim,fun a => Empty.elim a⟩
  have hr : Rep (fun w => ω (relabel f w)) := h.valid _ _
  refine ⟨view (remote U ω) f 1,subset_closedConvexHull ⟨?_,Empty,_,f,1,rfl⟩⟩
  change tested _ f 1 [] = 1
  rw [at_zero,Matrix.conjTranspose_one,one_mul,moment_one hr,relabel_nil,h.unit]

theorem scaled (M : Joint V) (f : X ↪ V) (D : Op X) {a : ℝ} (ha : 0 ≤ a) :
    view M f ((Real.sqrt a : ℂ) • D) = a • view M f D := by
  funext w l
  have he : (Real.sqrt a : ℂ) * ↑(Real.sqrt a) = ↑a := by
    exact_mod_cast Real.mul_self_sqrt ha
  simp only [view,tested,Matrix.conjTranspose_smul,Complex.conj_ofReal,
    Complex.star_def,smul_mul_assoc,mul_smul_comm,Matrix.smul_apply,
    smul_eq_mul,Pi.smul_apply,Complex.real_smul,Finset.mul_sum,mul_assoc]
  simp only [← mul_assoc (Real.sqrt a : ℂ) (Real.sqrt a : ℂ),he]

theorem ray (h : Local ω) (ha : Uniaxial (remote U ω)) (f : X ↪ V) (D : Op X) :
    view (remote U ω) f D ∈ rays (hull (remote U ω)) := by
  obtain ⟨ψ,hψ⟩ := ensemble_family (h X f)
  let a := ∑ i, mass (D *ᵥ ψ i)
  have hm : tested (remote U ω) f D [] = (a:ℂ) := by
    rw [at_zero,hψ,moment_family]
    simp only [ev_square,a,Complex.ofReal_sum]
  have hn : 0 ≤ a := Finset.sum_nonneg (fun _ _ => mass_nonneg _)
  rcases hn.eq_or_lt with hz|hp
  · obtain ⟨P,hP⟩ := inhabited_hull h U
    refine ⟨0,le_rfl,P,hP,?_⟩
    rw [zero_smul]
    funext w l
    apply norm_le_zero_iff.mp
    exact (tested_le ha f D l).trans_eq (by rw [hm,← hz,Complex.ofReal_zero,Complex.zero_re])
  refine ⟨a,hp.le,a⁻¹ • view (remote U ω) f D,subset_closedConvexHull ⟨?_,X,_,f,
    (Real.sqrt a⁻¹ : ℂ) • D,(scaled _ _ _ (inv_nonneg.mpr hp.le)).symm⟩,
    (smul_inv_smul₀ hp.ne' _).symm⟩
  change a⁻¹ • tested _ f D [] = 1
  rw [hm,Complex.real_smul,Complex.ofReal_inv,inv_mul_cancel₀ (Complex.ofReal_ne_zero.mpr hp.ne')]

end Probe
end Nematic
