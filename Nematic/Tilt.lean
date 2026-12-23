module

public import Nematic.Orientation

/-!
# A three-axis rotation detecting unequal lower eigenvalues
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace Nematic


open Matrix

variable {p q r : C} {v : C → ℝ}

theorem sum_three (hpq : p ≠ q) (hpr : p ≠ r) (hqr : q ≠ r) (f : C → ℝ) :
    ∑ i, f i = f p + f q + f r := by
  have he : (Finset.univ : Finset C) = {p,q,r} := by
    symm
    apply Finset.eq_univ_of_card
    simp [hpq,hpr,hqr,C]
  rw [he]
  simp [hpq,hpr,hqr,add_assoc]

def tiltFrame (p q : C) (a b t : ℝ) : RMat :=
  Matrix.of fun i j => if j=p then ![t*a,t*a,b] i
    else if j=q then ![t,-t,0] i else ![t*b,t*b,-a] i

set_option maxHeartbeats 600000 in
theorem tilt_frame (hpq : p ≠ q) (hpr : p ≠ r) (hqr : q ≠ r)
    {a b t : ℝ} (hu : a^2 + b^2 = 1) (ht : t^2 = 1/2) : Frame (tiltFrame p q a b t) := by
  have h₁ : t*a*(t*a)+t*t+t*b*(t*b)=1 := by linear_combination t^2*hu + 2*ht
  have h₂ : t*a*(t*a)+t*(-t)+t*b*(t*b)=0 := by linear_combination t^2*hu
  rw [Frame,mul_eq_one_comm]
  ext i j
  rw [Matrix.mul_apply,sum_three hpq hpr hqr]
  fin_cases i <;> fin_cases j <;>
    norm_num [tiltFrame,Ne.symm hpq,Ne.symm hpr,Ne.symm hqr,Matrix.one_apply,Fin.reduceFinMk]
      <;> linarith

theorem tilt_values (hpq : p ≠ q) (hpr : p ≠ r) (hqr : q ≠ r) (a b t : ℝ)
    (v : C → ℝ) :
    let R := tiltFrame p q a b t
    let T := R * diagonal v * Rᵀ
    T 0 1 = t^2 * (a^2 * v p + b^2 * v r - v q) ∧
    T 1 2 = t*a*b*(v p-v r) ∧ T 2 0 = t*a*b*(v p-v r) := by
  have he (R : RMat) (i j : C) : (R * diagonal v * Rᵀ) i j =
      R i p * v p * R j p + R i q * v q * R j q + R i r * v r * R j r := by
    rw [Matrix.mul_apply,sum_three hpq hpr hqr]
    simp
  simp only [he]
  norm_num [tiltFrame,Ne.symm hpq,Ne.symm hpr,Ne.symm hqr]
  exact ⟨by ring,by ring,by ring⟩

theorem CyclePositive.mix (h : CyclePositive v)
    (hpq : p ≠ q) (hpr : p ≠ r) (hqr : q ≠ r) (hd : v p ≠ v r)
    {s : ℝ} (hs : 0 < s) (hu : s < 1) : v q ≤ (1-s)*v p + s*v r := by
  let a := Real.sqrt (1-s)
  let b := Real.sqrt s
  let t := Real.sqrt (1/2)
  have ha : a^2 = 1-s := Real.sq_sqrt (sub_nonneg.mpr hu.le)
  have hb : b^2 = s := Real.sq_sqrt hs.le
  have ht : t^2 = 1/2 := Real.sq_sqrt (by norm_num)
  have hr := tilt_frame hpq hpr hqr (by rw [ha,hb]; ring : a^2 + b^2 = 1) ht
  have hf := h _ hr 0 1 2
  obtain ⟨h1,h2,h3⟩ := tilt_values hpq hpr hqr a b t v
  dsimp only at hf
  rw [h1,h2,h3,mul_assoc,← sq,ht,ha,hb] at hf
  have hn : t*a*b*(v p - v r) ≠ 0 := by
    apply mul_ne_zero _ (sub_ne_zero.mpr hd)
    have he : 0 < 1-s := sub_pos.mpr hu
    unfold t a b
    positivity
  have hh := nonneg_of_mul_nonneg_left hf (sq_pos_of_ne_zero hn)
  linarith

theorem CyclePositive.compare (h : CyclePositive v)
    (hpq : p ≠ q) (hpr : p ≠ r) (hqr : q ≠ r) (hd : v p ≠ v r) : v q ≤ v p := by
  have ht : Tendsto (fun s : ℝ => (1-s)*v p+s*v r) (𝓝[>] 0) (𝓝 (v p)) := by
    have hc : Continuous (fun s : ℝ => (1-s)*v p+s*v r) := by fun_prop
    simpa using (hc.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Set.Ioi (0 : ℝ)))
  refine ge_of_tendsto ht ?_
  filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds
    (gt_mem_nhds (by norm_num : (0 : ℝ) < 1))] with s hs hu
  exact h.mix hpq hpr hqr hd hs hu

theorem CyclePositive.shape (h : CyclePositive v) (hv : ∀ i, 0 ≤ v i) (ht : ∑ i, v i = 1) :
    ∃ (r : C) (u : ℝ), u ∈ Set.Icc (0 : ℝ) 1 ∧
      ∀ i, v i = (1-u)/3 + if i=r then u else 0 := by
  obtain ⟨p,_,hp⟩ := Finset.exists_min_image Finset.univ v Finset.univ_nonempty
  obtain ⟨r,_,hr⟩ := Finset.exists_max_image Finset.univ v Finset.univ_nonempty
  have hmin (i : C) := hp i (Finset.mem_univ _)
  have hmax (i : C) := hr i (Finset.mem_univ _)
  let u := v r - v p
  have hf (i : C) : v i = v p + if i=r then u else 0 := by
    by_cases hir : i = r
    · subst i; simp [u]
    rw [ite_eq_right hir,add_zero]
    by_cases hpi : p = i
    · rw [hpi]
    by_cases hd : v p = v r
    · exact le_antisymm ((hmax i).trans_eq hd.symm) (hmin i)
    exact le_antisymm (h.compare hpi (ne_of_apply_ne v hd) hir hd) (hmin i)
  have hs : 3 * v p + u = 1 := by
    have he : ∑ i, v i = ∑ i : C, (v p + if i=r then u else 0) :=
      Finset.sum_congr rfl fun _ _ => hf _
    rw [ht] at he
    simpa [Finset.sum_add_distrib,C] using he.symm
  refine ⟨r,u,⟨sub_nonneg.mpr (hmin r),by linarith [hv p]⟩,?_⟩
  intro i
  exact (hf i).trans (congrArg (· + if i=r then u else 0) (by linarith : v p = (1-u)/3))

end Nematic
