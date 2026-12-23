module

public import Nematic.Algebra

/-!
# Variational principle on arbitrary finite graphs and compactness
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace Nematic


section Forms

variable {X : Type} [Fintype X] {J K : ℝ} {E : Bonds X} {m : Table X}

theorem ev_real {A : Op X} (hA : A.IsHermitian) (φ : Wave X) :
    ev φ A = ((ev φ A).re : ℂ) := by
  have he := ev_adjoint φ A
  rw [hA.eq] at he
  have hi := congrArg Complex.im he
  simp only [Complex.conj_im] at hi
  exact Complex.ext rfl (by rw [Complex.ofReal_im]; linarith)

open scoped ComplexOrder
theorem ev_real_le_posSemidef {A : Op X} (hA : A.IsHermitian)
    (h : ∀ φ, 0 ≤ (ev φ A).re) : A.PosSemidef := by
  apply Matrix.PosSemidef.of_dotProduct_mulVec_nonneg hA
  intro φ
  change 0 ≤ ev φ A
  rw [ev_real hA φ]
  exact_mod_cast h φ

theorem quadratic_kernel {A : Op X} (ha : A.PosSemidef) {φ : Wave X} :
    (ev φ A).re = 0 ↔ A *ᵥ φ = 0 := by
  rw [← ha.dotProduct_mulVec_zero_iff]
  change _ ↔ ev φ A = 0
  exact ⟨fun h => (ev_real ha.isHermitian φ).trans (by rw [h]; simp),
    fun h => by rw [h]; rfl⟩

omit [Fintype X] in
theorem continuous_gain (J K : ℝ) (x y : X) : Continuous (fun m : Table X => gain J K m x y) := by
  unfold gain
  fun_prop

omit [Fintype X] in
theorem continuous_score (J K : ℝ) (E : Bonds X) : Continuous (score J K E) :=
  continuous_finsetSum _ fun e _ => continuous_gain J K e.1 e.2

omit [Fintype X] in
theorem score_add (J K : ℝ) (E : Bonds X) (m n : Table X) :
    score J K E (m + n) = score J K E m + score J K E n := by
  simp only [score,gain,Pi.add_apply,Complex.add_re,mul_add,Finset.sum_add_distrib]
  abel

omit [Fintype X] in
theorem score_scale (J K : ℝ) (E : Bonds X) (c : ℝ) (m : Table X) :
    score J K E (c • m) = c * score J K E m := by
  simp only [score,gain,Pi.smul_apply,Complex.smul_re,smul_eq_mul,mul_add,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro e _
  congr 1
  · ring
  apply Finset.sum_congr rfl
  intro a _
  apply Finset.sum_congr rfl
  intro b _
  ring

theorem ground_of_pure_le {ψ : Wave X} (h : mass ψ = 1)
    (le : ∀ φ, mass φ = 1 → score J K E (pureMoments φ) ≤ score J K E (pureMoments ψ)) :
    Ground J K E (pureMoments ψ) := by
  refine ⟨pure_ensemble h,fun n hn => ?_⟩
  refine ensemble_induction hn (fun m => score J K E m ≤ score J K E (pureMoments ψ))
    (isClosed_le (continuous_score _ _ _) continuous_const) ?_ le
  intro u hu v hv a b ha hb hab
  rw [score_add,score_scale,score_scale]
  exact (add_le_add (mul_le_mul_of_nonneg_left hu ha) (mul_le_mul_of_nonneg_left hv hb)).trans_eq
    (by rw [← add_mul,hab,one_mul])

theorem exists_ground (J K : ℝ) (E : Bonds X) :
    ∃ ψ : Wave X, mass ψ = 1 ∧ Ground J K E (pureMoments ψ) := by
  have hc : Continuous (pureMoments (X := X)) := continuous_pi fun _ => continuous_ev _
  obtain ⟨ψ,hψ,hmax⟩ := (unit_compact X).exists_isMaxOn (unit_nonempty X)
    ((continuous_score J K E).comp hc).continuousOn
  exact ⟨ψ,hψ,ground_of_pure_le hψ (fun φ hφ => hmax hφ)⟩

def gapOp (J K : ℝ) (E : Bonds X) (m : Table X) : Op X :=
  hamiltonian J K E + (score J K E m : ℂ) • (1 : Op X)

theorem gap_moment (J K : ℝ) (he : Simple E) (m : Table X) {n : Table X} (hn : Rep n) :
    (moment n (gapOp J K E m)).re = score J K E m * (n []).re - score J K E n := by
  rw [gapOp,moment_add,moment_smul,moment_one hn,score_eq J K he n hn]
  simp [add_comm]

theorem Ground.positive (h : Ground J K E m) (he : Simple E) :
    (gapOp J K E m).PosSemidef := by
  apply ev_real_le_posSemidef
  · apply (hamiltonian_hermitian J K he).add
    simp [Matrix.IsHermitian, Matrix.conjTranspose_smul]
  intro φ
  obtain ⟨η,hη,hφ⟩ := pure_normalize φ
  rw [← moment_pure,gap_moment _ _ he _ (rep_pure _),hφ,score_scale,Pi.smul_apply,
    ensemble_empty (pure_ensemble hη),Complex.smul_re,Complex.one_re,smul_eq_mul,mul_one,
    mul_comm (score J K E m)]
  exact sub_nonneg.mpr (mul_le_mul_of_nonneg_left (h.2 _ (pure_ensemble hη)) (mass_nonneg _))

theorem Ground.zero (h : Ground J K E m) (he : Simple E) :
    (moment m (gapOp J K E m)).re = 0 := by
  rw [gap_moment _ _ he _ (ensemble_family h.1),ensemble_empty h.1]
  simp

theorem Ground.support (h : Ground J K E m) (he : Simple E)
    {ι : Type} [Fintype ι] {ψ : ι → Wave X} (hm : m = family ψ) (i : ι) :
    gapOp J K E m *ᵥ ψ i = 0 := by
  have hz := h.zero he
  conv at hz => lhs; arg 1; arg 1; rw [hm]
  rw [moment_family,Complex.re_sum] at hz
  rw [← quadratic_kernel (h.positive he)]
  refine (Finset.sum_eq_zero_iff_of_nonneg (fun j _ => ?_)).mp hz i (Finset.mem_univ _)
  rw [← moment_pure,gap_moment _ _ he _ (rep_pure _)]
  obtain ⟨η,hη,hφ⟩ := pure_normalize (ψ j)
  rw [hφ,score_scale,Pi.smul_apply,ensemble_empty (pure_ensemble hη),Complex.smul_re,
    Complex.one_re,smul_eq_mul,mul_one,mul_comm (score J K E m)]
  exact sub_nonneg.mpr (mul_le_mul_of_nonneg_left (h.2 _ (pure_ensemble hη)) (mass_nonneg _))

theorem Ground.right (h : Ground J K E m) (he : Simple E) (A : Op X) :
    moment m (A * gapOp J K E m) = 0 := by
  obtain ⟨ψ,hψ⟩ := ensemble_family h.1
  conv => lhs; arg 1; rw [hψ]
  rw [moment_family]
  simp [ev,← Matrix.mulVec_mulVec,h.support he hψ]

theorem Ground.left (h : Ground J K E m) (he : Simple E) (A : Op X) :
    moment m (gapOp J K E m * A) = 0 := by
  have hh := Rep.adj (ensemble_family h.1) (Aᴴ * gapOp J K E m)
  simpa [Matrix.conjTranspose_mul,(h.positive he).isHermitian.eq,h.right he] using hh

end Forms

section Limits

variable {V : Type} {J K : ℝ} {B : ℕ → Box V} {ω : Table V}

theorem Limit.localState (h : Limit J K B ω)
    (hi : ∀ x y, ∀ᶠ n in atTop, (B n).p x = (B n).p y → x = y) : Local ω := by
  obtain ⟨m,hm,hw⟩ := h
  intro X _ f
  apply isClosed_closedConvexHull.mem_of_tendsto ((continuous_relabel f).continuousAt.tendsto.comp hw)
  have hf : ∀ᶠ n in atTop, ∀ i j, (B n).p (f i) = (B n).p (f j) → f i = f j :=
    eventually_all.mpr fun i => eventually_all.mpr fun j => hi _ _
  filter_upwards [hf] with n hn
  let g : X ↪ (B n).X := ⟨(B n).p ∘ f,fun i j h => f.injective (hn i j h)⟩
  have hr := Rep.restrict (ensemble_family (hm n).1) g
  simp only [Function.comp_apply,relabel_comp]
  exact hr.normal (ensemble_empty (hm n).1)

theorem exists_limit [Countable V] (J K : ℝ) (B : ℕ → Box V) :
    ∃ (u : ℕ → ℕ) (ω : Table V), StrictMono u ∧ Limit J K (B ∘ u) ω := by
  choose ψ _ h using fun n => exists_ground J K (B n).edges
  obtain ⟨ω,_,u,hu,hw⟩ := (table_compact V).tendsto_subseq
    (x := fun n w => pureMoments (ψ n) (relabel (B n).p w)) (fun n w _ => by
      rw [Metric.mem_closedBall,dist_zero_right]
      exact ensemble_bound (h n).1 _)
  exact ⟨u,ω,hu,fun n => pureMoments (ψ (u n)),fun n => h _,hw⟩

end Limits

end Nematic
