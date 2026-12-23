module

public import Nematic.Quiet

/-!
# Summing the conditional variational inequalities without independence
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace Nematic


namespace Instrument

variable {X ι : Type} [Fintype X] {D : Instrument X}
  {L : ℕ} {J K : ℝ} {F : Bonds X} {A : Mat}

theorem batch (hL : Even (L+3)) (ht : 0 ≤ K + 2*J) (hu : 0 ≤ -J)
    (ha : ∀ i j, (A i j).im = 0) (f : ι → X ↪ Site L)
    (hd : ∀ i, D.Fits F (torus L).edges (f i)) (sep : ∀ i j, i ≠ j → ∀ x y, f i x ≠ f j y)
    (s : Finset ι) (m : Table (Site L)) (hm : Rep m) (w : Site L → ℝ)
    (hw : ∀ i ∈ s, ∀ x, w (f i x) = 0) :
    income J K (torus L).edges m A w +
      ∑ i ∈ s, D.profit J K F (pull (f i) m) A ≤ boxPressure J K L * volume L * (m []).re := by
  induction s using Finset.induction_on generalizing m w with
  | empty =>
    rw [Finset.sum_empty,add_zero,income_eq]
    exact gaussian hL ht hu hm ha w
  | @insert i s hi ih =>
    let B := D.lift (f i)
    let n := fun b => post m (B.k b)
    have h (b : Bool) : ∀ j ∈ s, ∀ x, (w + B.v b) (f j x) = 0 := by
      intro j hj x
      have he := sep i j (by rintro rfl; contradiction)
      rw [Pi.add_apply,hw j (Finset.mem_insert_of_mem hj),zero_add]
      exact D.lift_v_out _ _ _ fun z => he z x
    have ht' (b) := ih (n b) (hm.post _) _ (h b)
    have hp : (∑ j ∈ s, D.profit J K F (pull (f j) (n true)) A) +
        ∑ j ∈ s, D.profit J K F (pull (f j) (n false)) A =
        ∑ j ∈ s, D.profit J K F (pull (f j) m) A := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j hj => ?_
      rw [← D.profit_add]
      change D.profit _ _ _ (pull (f j) (B.mix m)) _ = _
      rw [D.separate _ _ (sep i j (by rintro rfl; contradiction)) hm]
    have he := (hd i).charge hm J K A (hw i (Finset.mem_insert_self ..))
    have hn : (n true []).re + (n false []).re = (m []).re := congrArg Complex.re (B.weight hm)
    have hsum := add_le_add (ht' true) (ht' false)
    rw [← mul_add,hn] at hsum
    rw [Finset.sum_insert hi]
    unfold n B at hsum hp
    linarith only [he,hsum,hp]

end Instrument
end Nematic
