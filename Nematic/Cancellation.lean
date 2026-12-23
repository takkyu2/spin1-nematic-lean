module

public import Nematic.Form

/-!
# Cancellation for disjoint perturbations and degree bounds
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace Nematic


open scoped ComplexOrder

variable {X : Type} {J K : ℝ} {E : Bonds X} {x y : X}

def closeSet (E : Bonds X) (x : X) :=
  insert x ((incident E x).image Prod.fst ∪ (incident E x).image Prod.snd)

theorem close_card (d : ℕ) (hd : (incident E x).card ≤ d) :
    (closeSet E x).card ≤ 2*d+1 := by
  apply (Finset.card_insert_le _ _).trans
  apply Nat.add_le_add_right
  exact (Finset.card_union_le _ _).trans
    ((Nat.add_le_add (Finset.card_image_le.trans hd) (Finset.card_image_le.trans hd)).trans_eq
      (two_mul _).symm)

theorem not_close (h : y ∉ closeSet E x) :
    x ≠ y ∧ ∀ e ∈ E, (e.1 ≠ x ∧ e.2 ≠ x) ∨ (e.1 ≠ y ∧ e.2 ≠ y) := by
  constructor
  · exact fun he => h (by rw [he]; exact Finset.mem_insert_self _ _)
  intro e he
  by_cases hi : e.1 = x ∨ e.2 = x
  · right
    have hf := mem_incident.mpr ⟨he,hi⟩
    exact ⟨fun hy => h (Finset.mem_insert_of_mem (Finset.mem_union_left _
      (Finset.mem_image.mpr ⟨e,hf,hy⟩))),fun hy => h (Finset.mem_insert_of_mem
        (Finset.mem_union_right _ (Finset.mem_image.mpr ⟨e,hf,hy⟩)))⟩
  exact Or.inl (not_or.mp hi)

variable [Fintype X] {m g : Table X} {A : Mat} {H : Op X}

def cancellation (P Q H : Op X) : Prop := P*H*Q + Q*H*P = H*(P*Q) + P*Q*H

theorem cancellation_of_commute {P Q H : Op X} (hp : Commute P Q)
    (h : Commute H P ∨ Commute H Q) : cancellation P Q H := by
  unfold cancellation
  rcases h with h|h
  · rw [← h.eq,mul_assoc H,mul_assoc Q,h.eq,← mul_assoc Q,hp.symm.eq]
  · rw [mul_assoc P,h.eq,← mul_assoc P,← h.eq,mul_assoc H,hp.symm.eq,add_comm]

theorem cancellation_add {P Q S T : Op X} (h : cancellation P Q S) (k : cancellation P Q T) :
    cancellation P Q (S+T) := by
  simp only [cancellation,mul_add,add_mul] at *
  rw [add_add_add_comm,h,k,add_add_add_comm]

theorem cancellation_sum {ι : Type} {P Q : Op X} {s : Finset ι} (f : ι → Op X)
    (hf : ∀ i ∈ s, cancellation P Q (f i)) : cancellation P Q (∑ i ∈ s, f i) := by
  simp only [cancellation,Finset.mul_sum,Finset.sum_mul,← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl hf

theorem bond_commute {e : X × X} (h : e.1 ≠ x ∧ e.2 ≠ x) (J K : ℝ) (A : Mat) :
    Commute ((J : ℂ) • dotSpin e.1 e.2 - (K : ℂ) • dotSpin e.1 e.2 ^ 2) (put x A) := by
  have he : Commute (dotSpin e.1 e.2) (put x A) :=
    Commute.sum_left _ _ _ fun _ _ => (put_comm h.1 _ _).mul_left (put_comm h.2 _ _)
  exact (he.smul_left _).sub_left ((he.pow_left _).smul_left _)

theorem gap_cancel (h : y ∉ closeSet E x) (J K : ℝ) (g : Table X) (A : Mat) :
    cancellation (put x A) (put y A) (gapOp J K E g) := by
  obtain ⟨hxy,hf⟩ := not_close h
  have hp := put_comm hxy A A
  apply cancellation_add
  · refine cancellation_sum _ fun e he => cancellation_of_commute hp ?_
    exact (hf e he).imp (fun k => bond_commute k _ _ _) (fun k => bond_commute k _ _ _)
  exact cancellation_of_commute hp (Or.inl ((Commute.one_left _).smul_left _))

theorem form_far (hm : Rep m) (hh : H.IsHermitian)
    {P Q : Op X} (hp : Pᴴ = P) (hq : Qᴴ = Q) (hc : Commute P Q)
    (he : cancellation P Q H) : form m H P Q = form m H 1 (P*Q) := by
  have hk := congrArg (fun A => (moment m A).re) (show _ = _ from he)
  have h1 := form_symm hm hh P Q
  have h2 := form_symm hm hh 1 (P*Q)
  simp only [form,Matrix.conjTranspose_one,Matrix.conjTranspose_mul,hp,hq,hc.symm.eq,
    one_mul,mul_one,moment_add,Complex.add_re] at hk h1 h2 ⊢
  linarith

def localCost (J K : ℝ) (d : ℕ) : ℝ := d * (2 * bondBound J K)

def crossCost (J K : ℝ) (d : ℕ) (e : ℝ) := Real.sqrt (e * (e + 2 * localCost J K d))

omit [Fintype X] in
theorem cost_nn (J K : ℝ) (d : ℕ) : 0 ≤ localCost J K d :=
  mul_nonneg (by positivity) (mul_nonneg (by norm_num) (bound_nonneg J K))

theorem pair_cost (he : Simple E) (hg : Ground J K E g) (hm : m ∈ ensembles X)
    (ha : Mirror A) {e : ℝ} (hmn : score J K E g - score J K E m ≤ e)
    {d : ℕ} (hx : (incident E x).card ≤ d) (hy : (incident E y).card ≤ d) :
    form m (gapOp J K E g) (put x A) (put y A) ≤ crossCost J K d e +
      if y ∈ closeSet E x then e + localCost J K d else 0 := by
  have hr : Rep m := ensemble_family hm
  have hh := hg.positive he
  have h1 : 0 ≤ score J K E g - score J K E m := sub_nonneg.mpr (hg.2 m hm)
  have he0 := h1.trans hmn
  have hx' := gate_score hm J K E (ha.gate x) d hx
  have hy' := gate_score hm J K E (ha.gate y) d hy
  split
  · have h := form_cs hr hh (put x A) (put y A)
    apply h.trans
    apply le_add_of_nonneg_of_le (Real.sqrt_nonneg _)
    rw [← Real.sqrt_sq (add_nonneg he0 (cost_nn J K d))]
    apply Real.sqrt_le_sqrt
    rw [sq]
    refine mul_le_mul ?_ ?_ (form_nn hr hh _) (add_nonneg he0 (cost_nn J K d))
    · rw [form_gate he hm _ _ _ (ha.gate _),localCost]
      linarith
    · rw [form_gate he hm _ _ _ (ha.gate _),localCost]
      linarith
  · next h =>
    rw [add_zero,form_far hr hh.isHermitian (by rw [put_adj,ha.1]) (by rw [put_adj,ha.1])
      (put_comm (not_close h).1 A A) (gap_cancel h J K g A)]
    apply (form_cs hr hh _ _).trans
    apply Real.sqrt_le_sqrt
    refine mul_le_mul ?_ ?_ (form_nn hr hh _) he0
    · rwa [form_one he hm]
    rw [form_gate he hm _ _ _ ((ha.gate x).mul (ha.gate y)),← post_comp,localCost]
    have hz := gate_score (post_normal hm (ha.gate y)) J K E (ha.gate x) d hx
    linarith

end Nematic
