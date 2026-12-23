module

public import Nematic.SixBonds

/-!
# Periodic restriction and a surface correction for the strip state
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace Nematic


namespace Strip
variable {X D : Type} [Fintype D] [Fintype X] {L : ℕ}
  {S : Source D} {m : Table X} {p : ℕ → ℕ → C → X} {U : Op Bool} {V : Op X}

def place (p : ℕ → ℕ → C → X) (t : C) (x : Site L) := position p x.1.val (x.2.val + t.val)

theorem range_height (t : C) (x : Site L) :
    (x.2.val + t.val)/3+1 < L+6 := by
  have := x.2.val_lt
  have := t.isLt
  unfold C at *
  omega

def Stack.includeBox (h : Stack S (L+6) m p) (t : C) : Site L ↪ X where
  toFun := place p t
  inj' := by
    intro x y he
    have hx := range_height t x
    have hy := range_height t y
    have hi : x.1.val ≤ L+6 := by have := x.1.val_lt; omega
    have hj : y.1.val ≤ L+6 := by have := y.1.val_lt; omega
    have eq := h.legal _ hx.le _ hy.le _ hi _ hj (phase (x.2.val+t.val)) (phase (y.2.val+t.val)) he
    refine Prod.ext (ZMod.val_injective _ eq.2.1) (ZMod.val_injective _ ?_)
    have ht := congrArg Fin.val eq.2.2
    change (x.2.val+t.val)%3=(y.2.val+t.val)%3 at ht
    omega

omit [Fintype X] in
theorem place_forward (t : C) (x : Site L) (a : Bool) (h : ¬Nematic.seam L x a) :
    place p t (x + project L (step a)) =
      if a then position p x.1.val (x.2.val + t.val + 1)
      else position p (x.1.val+1) (x.2.val+t.val) := by
  cases a
  · have hx : x.1 ≠ last L := h
    simp [place,project,step,next_val _ hx]
  · have hx : x.2 ≠ last L := h
    simp [place,project,step,next_val _ hx,add_right_comm]

namespace Joined
variable {h : Stack S (L+6) m p} (g : Joined h U V)
include g

theorem boxEdge (J K : ℝ) (t : C) (x : Site L) (a : Bool) :
    S.data.unitGain U J K (phase (x.2.val+t.val)) a ≤
      gain J K (pull (h.includeBox t) (post m V)) x (x + project L (step a)) +
        if Nematic.seam L x a then 2 * bondBound J K else 0 := by
  let y := x.2.val+t.val
  let i := x.1.val
  have hi : i < L+6 := by have := x.1.val_lt; unfold i; omega
  rw [← g.localGain J K (range_height t x) hi a]
  change gain J K (post m V) (place p t x) _ ≤
    gain J K (post m V) (place p t x) (place p t (x + project L (step a))) + _
  by_cases hs : Nematic.seam L x a
  · rw [ite_eq_left hs]
    have hm := gain_bound (ensemble_bound g.valid) J K (place p t x)
    linarith only [(abs_le.mp (hm (place p t (x + project L (step a))))).1,
      (abs_le.mp (hm (if a then position p i (y+1) else position p (i+1) y))).2]
  · rw [place_forward t x a hs,ite_eq_right hs,add_zero]

theorem shiftedSum (J K : ℝ) (t : C) :
    (∑ x : Site L, ∑ a, S.data.unitGain U J K (phase (x.2.val+t.val)) a) ≤
      boxPressure J K L * volume L + 4 * bondBound J K * (L+3:ℝ) := by
  let q := pull (h.includeBox t) (post m V)
  have hv : q ∈ ensembles (Site L) :=
    ((show Rep (post m V) from ensemble_family g.valid).restrict (h.includeBox t)).normal
      (ensemble_empty g.valid)
  obtain ⟨_,_,hg⟩ := exists_ground J K (torus L).edges
  have hp := hg.2 q hv
  have hs := Finset.sum_le_sum (s:=Finset.univ) fun (x : Site L) _ => Finset.sum_le_sum (s:=Finset.univ) fun a _ => g.boxEdge J K t x a
  simp only [Finset.sum_add_distrib] at hs
  rw [Finset.sum_comm (f := fun x a => if Nematic.seam L x a then 2 * bondBound J K else 0),
    ← score_torus] at hs
  simp only [seam_sum,Finset.sum_const,Finset.card_univ,nsmul_eq_mul,Fintype.card_bool,Nat.cast_ofNat] at hs
  rw [hg.price,div_mul_cancel₀ _ (volume_pos _).ne']
  unfold q at hp
  linarith only [hp,hs]

end Joined

theorem phase_shift (x : ℕ) (a : C) : phase (x+a.val) = phase x + a := by
  apply Fin.ext
  rw [Fin.val_add]
  change (x+a.val)%3 = (x%3+a.val)%3
  omega

theorem Source.estimate (S : Source D) (hu : IsGate U) (J K : ℝ) (L : ℕ) :
    S.data.total U J K / 3 ≤ boxPressure J K L + 4*bondBound J K/(L+3:ℝ) := by
  obtain ⟨X,_,m,p,h⟩ := S.stack (L+6)
  obtain ⟨V,g⟩ := h.layer (by omega) hu
  have ht := Finset.sum_le_sum (s:=Finset.univ) (fun t _ => g.shiftedSum J K t)
  have he (x : Site L) : (∑ t : C, ∑ a, S.data.unitGain U J K (phase (x.2.val+t.val)) a)
      = S.data.total U J K := by
    simp only [phase_shift]
    exact Equiv.sum_comp (Equiv.addLeft (phase x.2.val)) (fun y => ∑ a, S.data.unitGain U J K y a)
  rw [Finset.sum_comm] at ht
  simp only [he,Finset.sum_const,Finset.card_univ,nsmul_eq_mul,show Fintype.card C = 3 by rfl,
    Nat.cast_ofNat,show (Fintype.card (Site L):ℝ) = volume L from rfl] at ht
  have hx : 4*bondBound J K/(L+3:ℝ)*volume L = 4*bondBound J K*(L+3:ℝ) := by
    rw [volume_eq]
    have hl : 0 < (L+3:ℝ) := by positivity
    field_simp
  apply le_of_mul_le_mul_right _ (volume_pos L)
  rw [add_mul,hx]
  linarith only [ht]

theorem Source.variational (S : Source D) (hu : IsGate U) {J K : ℝ} {ω : State}
    (h : Minimizes J K ω) : S.data.total U J K / 3 ≤ -densityEnergy J K ω := by
  have hh := ge_of_tendsto' ((box_pressure_limit J K).add (boundary_zero J K)) (S.estimate hu J K)
  simpa only [h.pressure,neg_neg,add_zero] using hh

end Strip
end Nematic
