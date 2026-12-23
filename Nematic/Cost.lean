module

public import Nematic.Comparison

/-!
# Variational cost of a single change on a finite graph
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace Nematic


section Cost

variable {X : Type} [Fintype X] {m : Table X} {J K : ℝ} {E : Bonds X}
  {ε : ℝ}

theorem Rep.gain_symm (h : Rep m) (J K : ℝ) {x y : X} (hne : x ≠ y) :
    gain J K m x y = gain J K m y x := by
  have hs (a b : C) :
      (m [(x,a,b),(y,b,a)]).re = (m [(y,a,b),(x,b,a)]).re := by
    have he := h.conj [(x,a,b),(y,b,a)]
    exact (congrArg Complex.re he).symm
  have hp (a b : C) : m [(x,a,b),(y,a,b)] = m [(y,a,b),(x,a,b)] :=
    h.swap (u := [(x,a,b)]) (v := [(y,a,b)]) (by simp [sites,hne])
  simp only [gain,hs,hp]

def Touch (f : Bool ↪ X) (e : X × X) : Prop :=
  e.1 = f false ∨ e.2 = f false ∨ e.1 = f true ∨ e.2 = f true

def tax (J K ε : ℝ) (f : Bool ↪ X) (e : X × X) :=
  if Touch f e then ε * (∑ v, rate J K v) else 0

omit [Fintype X] in
theorem tax_nonneg (h : Interior J K) (hε : 0 ≤ ε) (f : Bool ↪ X) (e : X × X) :
    0 ≤ tax J K ε f e := by
  unfold tax
  split
  · exact mul_nonneg hε (Finset.sum_nonneg fun v _ => (h.rate_pos v).le)
  exact le_rfl

omit [Fintype X] in
theorem tax_sum (h : Interior J K) (hε : 0 ≤ ε) (f : Bool ↪ X) (d : ℕ)
    (hd : ∀ b, (incident E (f b)).card ≤ d) :
    ∑ e ∈ E, tax J K ε f e ≤ (2*d : ℝ) * (∑ v, rate J K v) * ε := by
  let A := E.filter (Touch f)
  have he : A ⊆ incident E (f false) ∪ incident E (f true) := by
    intro e he
    obtain ⟨he,ht⟩ := Finset.mem_filter.mp he
    rw [Finset.mem_union,mem_incident,mem_incident]
    unfold Touch at ht
    tauto
  have ha : A.card ≤ 2*d :=
    (Finset.card_le_card he).trans ((Finset.card_union_le _ _).trans
      ((add_le_add (hd false) (hd true)).trans_eq (two_mul _).symm))
  have hh : (A.card : ℝ) ≤ 2*d := by exact_mod_cast ha
  simp only [tax,← Finset.sum_filter,Finset.sum_const,nsmul_eq_mul]
  exact (mul_le_mul_of_nonneg_right hh (mul_nonneg hε
    (Finset.sum_nonneg fun v _ => (h.rate_pos v).le))).trans_eq (by ring)

def adjusted (ε : ℝ) (m : Table X) (f : Bool ↪ X) (u : Move) :=
  rootState (blend ε (law m) f u)

theorem adjusted_mem (hm : m ∈ ensembles _) (hε : ε ∈ Set.Icc (0:ℝ) 1)
    (f : Bool ↪ X) (u : Move) : adjusted ε m f u ∈ ensembles X := by
  have hp := (prob_law hm).blend hε f u
  exact root_ensemble hp.nonneg hp.mass

theorem move_cost (h : Interior J K) (hm : m ∈ ensembles X) (hε : ε ∈ Set.Icc (0:ℝ) 1)
    (f g : Bool ↪ X) (u : Move) :
    gain J K m (g false) (g true) ≤ gain J K (adjusted ε m f u) (g false) (g true) +
      tax J K ε f (g false,g true) := by
  have hp := adjusted_mem hm hε f u
  rw [gain_jump _ _ (ensemble_family hm),gain_jump _ _ (ensemble_family hp),
    ensemble_empty hm,ensemble_empty hp]
  by_cases ht : Touch f (g false,g true)
  · rw [tax,ite_eq_left ht,add_assoc,Finset.mul_sum,← Finset.sum_add_distrib]
    refine add_le_add le_rfl (Finset.sum_le_sum fun v _ => ?_)
    have hb := (sub_le_iff_le_add.mp (blend_loss (prob_law hm) hε f g u v))
    have hu := (jump_dominate (ensemble_family hm) g v).trans hb
    exact (mul_le_mul_of_nonneg_left hu (h.rate_pos v).le).trans_eq (by unfold adjusted; ring)
  · have hd : Apart f g := by
      intro i j he
      apply ht
      unfold Touch
      cases i <;> cases j <;> simp [he]
    rw [tax,ite_eq_right ht,add_zero]
    exact add_le_add le_rfl (Finset.sum_le_sum fun v _ => mul_le_mul_of_nonneg_left
      ((jump_dominate (ensemble_family hm) g v).trans (hd.mono (prob_law hm) hε u v))
        (h.rate_pos v).le)

theorem move_cost_main (h : Interior J K) (hm : m ∈ ensembles X) (hε : ε ∈ Set.Icc (0:ℝ) 1)
    (f : Bool ↪ X) (u : Move) :
    rate J K u * (jump (adjusted ε m f u) f u - jump m f u) ≤
    gain J K (adjusted ε m f u) (f false) (f true) - gain J K m (f false) (f true) +
      ε * (∑ v, rate J K v) := by
  let n := adjusted ε m f u
  have hp := adjusted_mem hm hε f u
  rw [gain_jump _ _ (ensemble_family hp),gain_jump _ _ (ensemble_family hm),
    ensemble_empty hm,ensemble_empty hp,add_sub_add_left_eq_sub,← Finset.sum_sub_distrib,
    Finset.mul_sum,← Finset.sum_add_distrib]
  have ht (v : Move) :
      0 ≤ (rate J K v * jump n f v - rate J K v * jump m f v) + ε * rate J K v := by
    have hb : jump m f v - ε ≤ jump n f v :=
      (sub_le_sub (jump_dominate (ensemble_family hm) f v) le_rfl).trans
        (blend_loss (prob_law hm) hε f f u v)
    linarith only [mul_le_mul_of_nonneg_left hb (h.rate_pos v).le]
  exact le_trans (by rw [mul_sub]; exact le_add_of_nonneg_right (mul_nonneg hε.1
    (h.rate_pos u).le)) (Finset.single_le_sum (fun v _ => ht v) (Finset.mem_univ u))

def Joins (E : Bonds X) (f : Bool ↪ X) : Prop :=
  (f false,f true) ∈ E ∨ (f true,f false) ∈ E

theorem adjusted_le (h : Interior J K) (hm : m ∈ ensembles X) (hε : ε ∈ Set.Icc (0:ℝ) 1)
    (he : Simple E) (f : Bool ↪ X) (hf : Joins E f) (u : Move)
    (d : ℕ) (hd : ∀ b, (incident E (f b)).card ≤ d) :
    rate J K u * (jump (adjusted ε m f u) f u - jump m f u) ≤
    score J K E (adjusted ε m f u) - score J K E m +
      (2*d : ℝ) * (∑ v, rate J K v) * ε := by
  let n := adjusted ε m f u
  let cost (e : X × X) := gain J K n e.1 e.2 - gain J K m e.1 e.2 + tax J K ε f e
  have hg (e : X × X) (he' : e ∈ E) : 0 ≤ cost e := by
    have hc := move_cost h hm hε f (pairEmb (he e he').1) u
    change gain J K m e.1 e.2 ≤ gain J K n e.1 e.2 + tax J K ε f e at hc
    unfold cost
    linarith
  have hs : ∑ e ∈ E, cost e ≤ score J K E n - score J K E m +
      (2*d : ℝ) * (∑ v, rate J K v) * ε := by
    simp only [cost,Finset.sum_add_distrib,Finset.sum_sub_distrib,score]
    exact add_le_add le_rfl (tax_sum h hε.1 f d hd)
  apply le_trans _ hs
  have hb := move_cost_main h hm hε f u
  rcases hf with hf|hf
  · apply le_trans _ (Finset.single_le_sum hg hf)
    simpa [cost,tax,Touch,n] using hb
  · apply le_trans _ (Finset.single_le_sum hg hf)
    have ht := f.injective.ne (by decide : true ≠ false)
    simp only [cost,Rep.gain_symm (ensemble_family (adjusted_mem hm hε f u)) J K ht,
      Rep.gain_symm (ensemble_family hm) J K ht,tax,Touch,n]
    simpa using hb

end Cost
end Nematic
