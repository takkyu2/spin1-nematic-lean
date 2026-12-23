module

public import Nematic.Cancellation

/-!
# Vanishing energy cost for a mean of distant tests
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace Nematic


variable {X V : Type} [Fintype X] {J K : ℝ} {E : Bonds X}
  {g m : Table X} {f : V → X} {F : Finset V} {A : Mat}

def totalOp (f : V → X) (F : Finset V) (A : Mat) := ∑ i ∈ F, put (f i) A

def testOp (f : V → X) (F : Finset V) (A : Mat) (c d : ℝ) : Op X :=
  (c : ℂ) • (1 : Op X) + ((d / F.card : ℝ) : ℂ) • totalOp f F A

def testCost (J K : ℝ) (D : ℕ) (c d : ℝ) (e : ℝ) (t : ℝ) :=
  2*c^2*e + 2*d^2*(crossCost J K D e + t*(2*D+1)*(e+localCost J K D))

theorem testCost_limit (J K : ℝ) (D : ℕ) (c d : ℝ) {e t : ℕ → ℝ}
    (he : Tendsto e atTop (𝓝 0)) (ht : Tendsto t atTop (𝓝 0)) :
    Tendsto (fun n => testCost J K D c d (e n) (t n)) atTop (𝓝 0) := by
  have hf : Continuous (fun p : ℝ × ℝ => testCost J K D c d p.1 p.2) := by
    unfold testCost crossCost
    fun_prop
  simpa [testCost,crossCost,Function.comp_def] using hf.continuousAt.tendsto.comp (he.prodMk_nhds ht)

theorem total_form (m : Table X) (H : Op X) (f : V → X) (F : Finset V) (A : Mat) :
    form m H (totalOp f F A) (totalOp f F A) =
    ∑ x ∈ F, ∑ y ∈ F, form m H (put (f x) A) (put (f y) A) := by
  simp only [form,totalOp,Matrix.conjTranspose_sum,Finset.sum_mul,Finset.mul_sum,
    moment_sum,Complex.re_sum]
  rw [Finset.sum_comm]

omit [Fintype X] in
theorem close_bound {D : ℕ} (hf : Set.InjOn f F)
    {x : X} (hx : (incident E x).card ≤ D) {u : ℝ} (hu : 0 ≤ u) :
    (∑ y ∈ F, if f y ∈ closeSet E x then u else 0) ≤ (2*D+1 : ℝ) * u := by
  let T := F.filter fun y => f y ∈ closeSet E x
  have hb : T.image f ⊆ closeSet E x := by
    intro i hi
    obtain ⟨y,hy,rfl⟩ := Finset.mem_image.mp hi
    exact (Finset.mem_filter.mp hy).2
  have hl : T.card ≤ 2*D+1 := by
    rw [← Finset.card_image_of_injOn (f := f) (s := T) (hf.mono (Finset.filter_subset _ _))]
    exact (Finset.card_le_card hb).trans (close_card D hx)
  rw [← Finset.sum_filter,Finset.sum_const,nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (show (T.card : ℝ) ≤ 2*D+1 by exact_mod_cast hl) hu

theorem total_cost (he : Simple E) (hg : Ground J K E g) (hm : m ∈ ensembles X)
    (ha : Mirror A) {e : ℝ} (hmn : score J K E g - score J K E m ≤ e)
    {D : ℕ} (hf : Set.InjOn f F) (hd : ∀ x ∈ F, (incident E (f x)).card ≤ D) :
    form m (gapOp J K E g) (totalOp f F A) (totalOp f F A) ≤
      F.card * (F.card * crossCost J K D e + (2*D+1 : ℝ) * (e + localCost J K D)) := by
  have hu := add_nonneg ((sub_nonneg.mpr (hg.2 m hm)).trans hmn) (cost_nn J K D)
  rw [total_form]
  rw [← nsmul_eq_mul]
  apply Finset.sum_le_card_nsmul
  intro x hx
  apply (Finset.sum_le_sum (fun y hy => pair_cost he hg hm ha hmn (hd x hx) (hd y hy))).trans
  rw [Finset.sum_add_distrib,Finset.sum_const,nsmul_eq_mul]
  exact add_le_add le_rfl (close_bound hf (hd x hx) hu)

theorem test_cost (he : Simple E) (hg : Ground J K E g) (hm : m ∈ ensembles X)
    (ha : Mirror A) {e : ℝ} (hmn : score J K E g - score J K E m ≤ e)
    {D : ℕ} (hf : Set.InjOn f F) (hd : ∀ x ∈ F, (incident E (f x)).card ≤ D)
    (hne : F.Nonempty) (c d : ℝ) :
    let p := post m (testOp f F A c d)
    score J K E g * (p []).re - score J K E p ≤
      testCost J K D c d e (F.card : ℝ)⁻¹ := by
  have hr : Rep m := ensemble_family hm
  have hF : (F.card : ℝ) ≠ 0 := by exact_mod_cast hne.card_pos.ne'
  change score J K E g * (post _ _ []).re - score J K E (post _ _) ≤ _
  rw [← form_gap he hr,testOp]
  refine (form_sum_le hr (hg.positive he) _ _ _ _).trans ?_
  rw [form_one he hm]
  apply (add_le_add (mul_le_mul_of_nonneg_left hmn (by positivity : (0 : ℝ) ≤ 2*c^2))
    (mul_le_mul_of_nonneg_left (total_cost he hg hm ha hmn hf hd)
      (by positivity : (0 : ℝ) ≤ 2*(d/F.card)^2))).trans_eq
  unfold testCost
  field_simp

end Nematic
