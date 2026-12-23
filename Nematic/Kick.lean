module

public import Nematic.Between

/-!
# Double commutators and cancellation of probes away from the bond
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace Nematic


open Matrix
variable {X : Type} [Fintype X] {x y : X}

def smear (f : X → ℝ) (A : Mat) : Op X := ∑ z, (f z : ℂ) • put z A

theorem smear_herm (f : X → ℝ) {A : Mat} (ha : Aᴴ = A) : (smear f A)ᴴ = smear f A := by
  simp only [smear,conjTranspose_sum,conjTranspose_smul,Complex.star_def,Complex.conj_ofReal,
    put_adj,ha]

theorem smear_local {f : X → ℝ} (hx : f x = 0) (A : Mat) (a : Ind) :
    Commute (smear f A) (unitOp x a) := by
  apply Commute.sum_left
  intro i _
  by_cases h : i=x
  · rw [h,hx,Complex.ofReal_zero,zero_smul]
    exact Commute.zero_left _
  apply Commute.smul_left
  apply Commute.sum_left
  intro j _
  exact Commute.smul_left (unitOp_commute h j a) _

theorem site_self (x y : X) (A : Mat) : Commute (put x A) (put y A) := by
  by_cases h : x=y
  · subst y; exact Commute.refl _
  exact put_comm h _ _

theorem smear_comm (f : X → ℝ) (A : Mat) (x : X) : Commute (smear f A) (put x A) := by
  apply Commute.sum_left
  intro i _
  exact (site_self _ _ _).smul_left _

def kick (U H : Op X) := (U * H - H * U) * U - U * (U * H - H * U)

theorem kick_eq {U : Op X} (hu : Uᴴ = U) (H : Op X) :
    excitation U H = (1/2 : ℂ) • kick U H := by
  rw [excitation,hu,kick]
  simp only [Matrix.sub_mul,Matrix.mul_sub,Matrix.mul_assoc]
  module

theorem kick_smul (c : ℂ) (U H : Op X) : kick (c • U) H = c^2 • kick U H := by
  simp only [kick,Matrix.smul_mul,Matrix.mul_smul,← smul_sub,smul_smul,sq]

theorem kick_shift {U V H : Op X} (hc : Commute U V) (hh : Commute (U-V) H) :
    kick U H = kick V H := by
  have he : U * H - H * U = V * H - H * V := by
    have hb := hh.eq
    rw [Matrix.sub_mul,Matrix.mul_sub] at hb
    apply sub_eq_sub_iff_sub_eq_sub.mpr
    exact hb
  have h := (hc.sub_left (Commute.refl V))
  have hm := ((h.mul_right hh).sub_right (hh.mul_right h)).eq
  rw [kick,kick,he]
  rw [Matrix.sub_mul,Matrix.mul_sub _ U V] at hm
  exact sub_eq_sub_iff_sub_eq_sub.mpr hm.symm

theorem remove_constant (x : X) (a b : C) (H : Op X) :
    kick (put x (quad a b)) H = kick (symUnit x a b) H := by
  rw [put_quad]
  let m := symUnit x a b
  have hi : Commute (qConst a b • (1 : Op X) - m) ((-1:ℂ) • m) :=
    (((Commute.one_left m).smul_left _).sub_left (Commute.refl m)).smul_right _
  have hh := kick_shift (H := H) hi (by
    rw [neg_smul,one_smul,sub_neg_eq_add,sub_add_cancel]
    exact (Commute.one_left _).smul_left _)
  rw [hh,kick_smul,neg_sq,one_pow,one_smul]

theorem kick_edge (h : x ≠ y) (f : X → ℝ) (A : Mat) (H : Op X) (s : ℝ)
    (h1 : Commute ((s:ℂ) • put x A + put y A) H)
    (h2 : ∀ z, z ≠ x → z ≠ y → Commute (put z A) H) :
    kick (smear f A) H = ((f x - s*f y : ℝ) : ℂ)^2 • kick (put x A) H := by
  rw [← kick_smul]
  apply kick_shift ((smear_comm f A x).smul_right _)
  let D := (Finset.univ.erase x).erase y
  have he : smear f A - ((f x - s*f y : ℝ) : ℂ) • put x A =
      (∑ z ∈ D, (f z:ℂ) • put z A) + (f y:ℂ) • ((s:ℂ) • put x A + put y A) := by
    unfold D smear
    rw [← Finset.sum_erase_add _ _ (Finset.mem_univ x),← Finset.sum_erase_add _ _
      (Finset.mem_erase.mpr ⟨h.symm,Finset.mem_univ y⟩)]
    push_cast
    module
  rw [he]
  refine Commute.add_left ?_ (h1.smul_left _)
  apply Commute.sum_left
  intro z hz
  simp [D] at hz
  exact (h2 z hz.2 hz.1).smul_left _

end Nematic
