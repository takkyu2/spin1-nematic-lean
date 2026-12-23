module

public import Nematic.Factor

/-!
# Real diagonalization forced by the two-site sign
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace Nematic


open Matrix

def orbit (R : RMat) (P : Mat) := liftR R * P * (liftR R)ᴴ

theorem orbit_eval (R : RMat) (P : Mat) (a b : C) :
    orbit R P a b = ∑ i : Ind, entry R (a,b) i * P i.1 i.2 := by
  simp only [orbit,Matrix.mul_apply,liftR,Matrix.map_apply,conjTranspose_apply,
    Complex.star_def,Complex.conj_ofReal,Fintype.sum_prod_type,Finset.sum_mul,entry,Complex.ofReal_mul]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

theorem liftR_mul (R Q : RMat) : liftR (R*Q) = liftR R * liftR Q := by
  ext i j
  simp [liftR,Matrix.mul_apply]

theorem liftR_adj (R : RMat) : liftR Rᵀ = (liftR R)ᴴ := by
  ext i j
  simp [liftR]

theorem orbit_mul (R Q : RMat) (P : Mat) : orbit (R*Q) P = orbit R (orbit Q P) := by
  simp only [orbit,liftR_mul,conjTranspose_mul,mul_assoc]

theorem Frame.inv {R : RMat} (h : Frame R) : Frame Rᵀ := by
  rw [Frame,transpose_transpose]
  exact mul_eq_one_comm.mp h

theorem Frame.mul {R Q : RMat} (h : Frame R) (k : Frame Q) : Frame (R*Q) := by
  rw [Frame,transpose_mul,mul_assoc,← mul_assoc Rᵀ,show Rᵀ*R = 1 from h,one_mul]
  exact k

theorem liftR_one : liftR 1 = 1 := by
  ext i j
  by_cases h : i = j <;> simp [liftR,Matrix.one_apply,h]

theorem orbit_inv {R : RMat} (h : Frame R) (P : Mat) : orbit Rᵀ (orbit R P) = P := by
  rw [← orbit_mul,show Rᵀ*R = 1 from h,orbit,liftR_one,conjTranspose_one,one_mul,mul_one]

theorem orbit_real (R Q : RMat) : orbit R (liftR Q) = liftR (R * Q * Rᵀ) := by
  rw [orbit,liftR_mul,liftR_mul,liftR_adj]

structure Oriented (P : Mat) : Prop where
  adj : Pᴴ = P
  trace : P.trace = 1
  diag : ∀ R, Frame R → ∀ a, 0 ≤ (orbit R P a a).re
  pair : ∀ R, Frame R → ∀ a b, 0 ≤ (orbit R P a b * orbit R P a b).re
  cycle : ∀ R, Frame R → ∀ a b c, 0 ≤ (orbit R P a b * orbit R P b c * orbit R P c a).re

def center {V : Type} (M : Joint V) : Mat := Matrix.of fun i j => M [] [(i,j)]

theorem ProductForm.eval {V : Type} {M : Joint V} (h : ProductForm M) (R : RMat) (a b : C) :
    Nematic.push (blade R (a,b)) M = (orbit R (center M) a b) • M := by
  rw [h.push,orbit_eval]
  rfl

theorem oriented_center {V : Type} {U : Ultrafilter V} {S : Set (Table V)}
    (hs : ∀ η ∈ S, Signed η) {M : Joint V} (hm : M ∈ slab U S) (hu : Escapes U)
    (h : ProductForm M) : Oriented (center M) := by
  have hl : ∀ η ∈ S, Local η := fun _ h => (hs _ h).1
  have ht := slab_unit hl hm
  have hp (A : Mat) (z : ℂ) (M : Joint V) : push A (z • M) = z • push A M := by
    ext w l : 2
    simp [push_apply,Finset.mul_sum,mul_left_comm]
  constructor
  · ext i j
    exact (slab_adj hl hm (j,i)).symm
  · have e := congrArg (fun N : Joint V => N [] []) (slab_trace hl hm)
    simpa only [push_one,List.nil_append,ht,Matrix.trace,diag_apply,center,Matrix.of_apply] using e
  · intro R hr a
    simpa only [h.eval,Pi.smul_apply,smul_eq_mul,ht,mul_one] using slab_diag hl hm hr a
  · intro R hr a b
    simpa only [h.eval,hp,Pi.smul_apply,smul_eq_mul,ht,mul_one] using slab_pair hs hm hu hr a b
  · intro R hr a b c
    have e := slab_cycle hs hm hu hr a b c
    simp only [h.eval,hp,Pi.smul_apply,smul_eq_mul,ht,mul_one] at e
    convert e using 2
    ring

theorem real_spectrum (P : RMat) (hp : Pᴴ = P) :
    ∃ (R : RMat) (v : C → ℝ), Frame R ∧ R * P * Rᵀ = diagonal v := by
  have h : P.IsHermitian := hp
  let Q : RMat := h.eigenvectorUnitary
  have he (A : RMat) : Aᴴ = Aᵀ := by ext; simp
  have hQ : Frame Q := by rw [Frame,← he]; exact h.eigenvectorUnitary.property.1
  refine ⟨Qᵀ,h.eigenvalues,hQ.inv,?_⟩
  rw [transpose_transpose,← he]
  exact h.conjStarAlgAut_star_eigenvectorUnitary

theorem Oriented.diagonalize {P : Mat} (h : Oriented P) :
    ∃ (R : RMat) (v : C → ℝ), Frame R ∧ orbit R P = liftR (diagonal v) := by
  let Q := P.map Complex.re
  have hq : Qᴴ = Q := by
    ext i j
    have he := congrArg Complex.re (congrArg (fun M : Mat => M i j) h.adj)
    simpa [Q] using he
  obtain ⟨R,v,hr,he⟩ := real_spectrum Q hq
  refine ⟨R,v,hr,?_⟩
  have ha : (orbit R P)ᴴ = orbit R P := by
    simp only [orbit,conjTranspose_mul,conjTranspose_conjTranspose,h.adj,mul_assoc]
  have hb (i j : C) : (orbit R P i j).re = diagonal v i j := by
    rw [← he]
    simp only [orbit,Matrix.mul_apply,Complex.re_sum,Complex.mul_re,liftR,
      Matrix.map_apply,conjTranspose_apply,Complex.star_def,Complex.conj_ofReal,
      Complex.ofReal_re,Complex.ofReal_im,zero_mul,mul_zero,sub_zero,Q,transpose_apply]
  ext i j
  apply Complex.ext
  · exact hb _ _
  rw [liftR,Matrix.map_apply,Complex.ofReal_im]
  by_cases e : i = j
  · subst j
    have ht := congrArg Complex.im (congrArg (fun M : Mat => M i i) ha)
    simp only [conjTranspose_apply,Complex.star_def,Complex.conj_im] at ht
    linarith
  have hh := h.pair R hr i j
  rw [Complex.mul_re,hb,diagonal_apply_ne _ e,zero_mul] at hh
  nlinarith

def CyclePositive (v : C → ℝ) :=
  ∀ R : RMat, Frame R → ∀ i j k, let T := R * diagonal v * Rᵀ; 0 ≤ T i j * T j k * T k i

theorem Oriented.eigenvalues {P : Mat} (h : Oriented P) {R : RMat} {v : C → ℝ}
    (hr : Frame R) (he : orbit R P = liftR (diagonal v)) :
    (∀ i, 0 ≤ v i) ∧ (∑ i, v i) = 1 ∧ CyclePositive v := by
  refine ⟨fun i => ?_,?_,?_⟩
  · simpa [he,liftR] using h.diag R hr i
  · have ht : (orbit R P).trace = 1 := by
      rw [orbit,trace_mul_comm,← mul_assoc,hr.gate,one_mul,h.trace]
    rw [he] at ht
    simpa [Matrix.trace,liftR,← Complex.ofReal_sum] using ht
  intro Q hq i j k
  have hh := h.cycle _ (hq.mul hr) i j k
  rw [orbit_mul,he,orbit_real] at hh
  simpa [liftR,← Complex.ofReal_mul] using hh

end Nematic
