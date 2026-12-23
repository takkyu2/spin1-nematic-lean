module

public import Nematic.Push

/-!
# Approximating iterated limits with equally weighted finite samples
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace Nematic


variable {V : Type} {U : Ultrafilter V} {ω : Table V} {F : Finset V}

theorem Escapes.sample (hu : Escapes U) {P : V → Prop} {Q : V → V → Prop}
    (hp : ∀ᶠ x in U, P x) (hq : ∀ᶠ x in U, ∀ᶠ y in U, Q x y)
    (hs : ∀ x y, Q x y → Q y x) (k : ℕ) :
    ∃ F : Finset V, F.card = k ∧ (∀ x ∈ F, P x) ∧ ∀ x ∈ F, ∀ y ∈ F, x ≠ y → Q x y := by
  suffices ∃ F : Finset V, F.card = k ∧ (∀ x ∈ F, P x ∧ ∀ᶠ y in U, Q x y) ∧
      ∀ x ∈ F, ∀ y ∈ F, x ≠ y → Q x y by
    obtain ⟨F,hf,he,h⟩ := this
    exact ⟨F,hf,fun x hx => (he x hx).1,h⟩
  induction k with
  | zero => exact ⟨∅,rfl,by simp,by simp⟩
  | succ k ih =>
    obtain ⟨F,hf,he,h⟩ := ih
    have ha : ∀ᶠ y in U, ∀ x ∈ F, Q x y :=
      (eventually_all_finset F).mpr fun x hx => (he x hx).2
    obtain ⟨x,⟨hx,hx'⟩,hxF,hq'⟩ := ((hp.and hq).and ((hu.avoid F).and ha)).exists
    refine ⟨insert x F,by rw [Finset.card_insert_of_notMem hxF,hf],?_,?_⟩
    · intro y hy
      rcases Finset.mem_insert.mp hy with rfl|hy
      · exact ⟨hx,hx'⟩
      exact he y hy
    intro y hy z hz hn
    rcases Finset.mem_insert.mp hy with rfl|hy' <;> rcases Finset.mem_insert.mp hz with rfl|hz'
    · exact (hn rfl).elim
    · exact hs _ _ (hq' _ hz')
    · exact hq' _ hy'
    · exact h _ hy' _ hz' hn

def captures (U : Ultrafilter V) (ω : Table V) (A : Mat) (F : Finset V)
    (ε : ℝ) (w : Word V) :=
  (∀ x ∈ F, x ∉ sites w ∧ ‖tailAt ω x A w - push A (remote U ω) w []‖ < ε) ∧
  ∀ x ∈ F, ∀ y ∈ F, x ≠ y →
    ‖tailAt (tailAt ω y A) x A w - push A (push A (remote U ω)) w []‖ < ε

theorem Escapes.captures (hu : Escapes U) (h : Local ω) (A : Mat)
    (W : Finset (Word V)) (k : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∃ F : Finset V, F.card = k ∧ ∀ w ∈ W, Nematic.captures U ω A F ε w := by
  let P (x : V) := ∀ w ∈ W, x ∉ sites w ∧ ‖tailAt ω x A w - push A (remote U ω) w []‖ < ε
  let Q (x y : V) := ∀ w ∈ W,
    ‖tailAt (tailAt ω y A) x A w - push A (push A (remote U ω)) w []‖ < ε
  have hp : ∀ᶠ x in U, P x := by
    apply (eventually_all_finset W).mpr
    intro w _
    exact (hu.avoid (sites w)).and (by simpa [dist_eq_norm] using
      (Metric.tendsto_nhds.mp (h.push_limit U w A) ε hε))
  have hq : ∀ᶠ x in U, ∀ᶠ y in U, Q x y := by
    simp only [Q,eventually_all_finset]
    intro w _
    filter_upwards [Metric.tendsto_nhds.mp (h.pair_limit U w A A) ε hε] with x hx
    simpa only [dist_eq_norm,id_eq] using (h.tail_limit U w A A x).eventually
      (isOpen_lt (continuous_id.dist continuous_const) continuous_const |>.mem_nhds hx)
  have hs (x y) (he : Q x y) : Q y x := fun w hw => by
    by_cases hn : x = y
    · subst y; exact he _ hw
    rw [tailAt_swap h (Ne.symm hn)]
    exact he _ hw
  obtain ⟨F,hf,he,hr⟩ := hu.sample hp hq hs k
  exact ⟨F,hf,fun w hw => ⟨fun x hx => he x hx w hw,fun x hx y hy hn => hr x hx y hy hn w hw⟩⟩

def cmean (F : Finset V) (f : V → ℂ) : ℂ := (F.card : ℂ)⁻¹ * ∑ x ∈ F, f x

theorem cmean_sub (h : F.Nonempty) (f : V → ℂ) (z : ℂ) :
    cmean F f - z = cmean F (fun x => f x - z) := by
  have hF : (F.card : ℂ) ≠ 0 := by exact_mod_cast h.card_pos.ne'
  rw [cmean,cmean,Finset.sum_sub_distrib,Finset.sum_const,nsmul_eq_mul,mul_sub,
    ← mul_assoc,inv_mul_cancel₀ hF,one_mul]

theorem cmean_norm (F : Finset V) (f : V → ℂ) :
    ‖cmean F f‖ ≤ (F.card : ℝ)⁻¹ * ∑ x ∈ F, ‖f x‖ := by
  rw [cmean,norm_mul,norm_inv,Complex.norm_natCast]
  exact mul_le_mul_of_nonneg_left (norm_sum_le _ _) (by positivity)

theorem cmean_bound (h : F.Nonempty) {f : V → ℂ} {z : ℂ} {ε : ℝ}
    (he : ∀ x ∈ F, ‖f x - z‖ ≤ ε) : ‖cmean F f - z‖ ≤ ε := by
  have hF : (F.card : ℝ) ≠ 0 := by exact_mod_cast h.card_pos.ne'
  rw [cmean_sub h]
  apply (cmean_norm _ _).trans
  apply (mul_le_mul_of_nonneg_left (Finset.sum_le_sum he) (by positivity : 0 ≤ (F.card : ℝ)⁻¹)).trans_eq
  rw [Finset.sum_const,nsmul_eq_mul,← mul_assoc,inv_mul_cancel₀ hF,one_mul]

theorem cmean_pair_bound (h : F.Nonempty) {f : V → V → ℂ} {z : ℂ} {ε B : ℝ}
    (he : ∀ x ∈ F, ∀ y ∈ F, x ≠ y → ‖f x y - z‖ ≤ ε)
    (hd : ∀ x ∈ F, ‖f x x - z‖ ≤ B) (hε : 0 ≤ ε) :
    ‖cmean F (fun x => cmean F (f x)) - z‖ ≤ ε + (F.card : ℝ)⁻¹ * B := by
  have hF : (F.card : ℝ) ≠ 0 := by exact_mod_cast h.card_pos.ne'
  refine cmean_bound h ?_
  intro x hx
  rw [cmean_sub h]
  apply (cmean_norm _ _).trans
  have ht (y) (hy : y ∈ F) : ‖f x y - z‖ ≤ ε + if x=y then B else 0 := by
    by_cases hm : x = y
    · subst y; simpa using (hd x hx).trans (le_add_of_nonneg_left hε)
    simpa [hm] using he x hx y hy hm
  apply (mul_le_mul_of_nonneg_left (Finset.sum_le_sum ht) (by positivity : 0 ≤ (F.card : ℝ)⁻¹)).trans_eq
  rw [Finset.sum_add_distrib,Finset.sum_const,nsmul_eq_mul,Finset.sum_ite_eq,ite_eq_left hx,
    mul_add,← mul_assoc,inv_mul_cancel₀ hF,one_mul]

end Nematic
