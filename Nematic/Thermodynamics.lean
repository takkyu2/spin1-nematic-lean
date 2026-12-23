module

public import Nematic.Torus

/-!
# Energy density against all translation-invariant competitors
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace Nematic


variable {L : ℕ} {J K : ℝ} {ω η : State}

def bondBound (J K : ℝ) := |K| + 9 * (|J| + |K+J|)

theorem bound_nonneg (J K : ℝ) : 0 ≤ bondBound J K := by unfold bondBound; positivity

theorem gain_bound {X : Type} {m : Table X} (h : ∀ w, ‖m w‖ ≤ 1) (J K : ℝ) (x y : X) :
    |gain J K m x y| ≤ bondBound J K := by
  have hm (r : ℝ) (w : Word X) : |r * (m w).re| ≤ |r| := by
    rw [abs_mul]
    exact mul_le_of_le_one_right (abs_nonneg _) ((Complex.abs_re_le_norm _).trans (h w))
  have hs : (∑ _a : C, ∑ _b : C, (|J| + |K+J|)) = 9 * (|J| + |K+J|) := by
    simp [C]
    ring
  rw [bondBound,← hs]
  refine (abs_add_le _ _).trans (add_le_add (hm _ _) ?_)
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun a _ => ?_)
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun b _ => ?_)
  refine (abs_add_le _ _).trans (add_le_add ?_ (hm _ _))
  exact (hm _ _).trans_eq (abs_neg _)

theorem gain_relabel {X Y : Type} (J K : ℝ) (m : Table X) (f : Y → X) (x y : Y) :
    gain J K (fun w => m (relabel f w)) x y = gain J K m (f x) (f y) := rfl

theorem TI.gain_shift (h : TI ω) (J K : ℝ) (z x y : Cell) :
    gain J K ω (z+x) (z+y) = gain J K ω x y := by
  rw [← gain_relabel J K ω (z+·) x y,show (fun w => ω (relabel (z+·) w)) = ω from
    funext (h.2 z)]

theorem seam_edge (J K : ℝ) (h : TI ω) (x : Site L) (a : Bool) :
    gain J K ω 0 (step a) ≤ gain J K ω (liftSite L x) (liftSite L (x + project L (step a))) +
      if seam L x a then 2 * bondBound J K else 0 := by
  split
  · linarith only [(abs_le.mp (gain_bound h.1.bound J K 0 (step a))).2,
      (abs_le.mp (gain_bound h.1.bound J K (liftSite L x)
        (liftSite L (x + project L (step a))))).1]
  · rename_i hn
    rw [off_seam x a hn,add_zero]
    exact le_of_eq (by simpa using (h.gain_shift J K (liftSite L x) 0 (step a)).symm)

theorem seam_total (J K : ℝ) (L : ℕ) (h : TI ω) :
    -(volume L * densityEnergy J K ω) ≤
      score J K (torus L).edges (fun w => ω (relabel (liftSite L) w)) +
        4 * bondBound J K * (L + 3 : ℝ) := by
  have hs := Finset.sum_le_sum (s := Finset.univ) fun (x : Site L) _ =>
    Finset.sum_le_sum (s := Finset.univ) fun a _ => seam_edge J K h x a
  simp only [Finset.sum_add_distrib] at hs
  rw [Finset.sum_comm (f := fun x a => if seam L x a then 2 * bondBound J K else 0)] at hs
  rw [densityEnergy,score_torus]
  simp only [gain_relabel]
  simp only [Finset.sum_const, Finset.card_univ,nsmul_eq_mul,seam_sum,Fintype.card_bool,Nat.cast_ofNat] at hs
  rw [volume]
  linarith only [hs]

theorem Ground.comparison {m : Table (Site L)} (hg : Ground J K (torus L).edges m)
    (h : TI ω) :
    densityEnergy J K (averaged L m) ≤
      densityEnergy J K ω + 4 * bondBound J K / (L + 3 : ℝ) := by
  rw [averaged_energy,div_le_iff₀ (volume_pos L)]
  have hh := hg.2 _ (h.1 (Site L) (liftSite L))
  have hs := seam_total J K L h
  have he : (4 * bondBound J K / (L + 3 : ℝ)) * volume L = 4 * bondBound J K * (L + 3 : ℝ) := by
    rw [volume_eq]
    have hl : (0 : ℝ) < L + 3 := by positivity
    field_simp
  rw [add_mul,he]
  linarith only [hh,hs]

theorem boundary_zero (J K : ℝ) :
    Tendsto (fun L : ℕ => 4 * bondBound J K / (L + 3 : ℝ)) atTop (𝓝 0) :=
  tendsto_const_nhds.div_atTop (tendsto_atTop_add_const_right _ 3 tendsto_natCast_atTop_atTop)

theorem averaged_minimizes {L : ℕ → ℕ} {m : ∀ n, Table (Site (L n))}
    (hL : Tendsto L atTop atTop) (hm : ∀ n, Ground J K (torus (L n)).edges (m n))
    (hw : Tendsto (fun n => averaged (L n) (m n)) atTop (𝓝 ω)) : Minimizes J K ω := by
  refine ⟨averaged_limit hL (fun n => (hm n).1) hw, ?_⟩
  intro η hη
  have he := ((continuous_densityEnergy J K).continuousAt.tendsto.comp hw)
  have hv := (boundary_zero J K).comp hL
  have hp := le_of_tendsto_of_tendsto he (tendsto_const_nhds.add hv)
    (Eventually.of_forall fun n => (hm n).comparison hη)
  simpa using hp

theorem exists_minimizer (J K : ℝ) : ∃ ω, Minimizes J K ω := by
  choose ψ _ h using fun L => exists_ground J K (torus L).edges
  obtain ⟨ω,_,u,hu,hω⟩ := (table_compact Cell).tendsto_subseq
    (x := fun L => averaged L (pureMoments (ψ L))) (fun n => averaged_bound (h n).1)
  exact ⟨ω,averaged_minimizes (m := fun n => pureMoments (ψ (u n))) hu.tendsto_atTop
    (fun _ => h _) hω⟩

def pressure (J K : ℝ) := sSup {p | ∃ ω, TI ω ∧ p = -densityEnergy J K ω}

def boxPressure (J K : ℝ) (L : ℕ) :=
  sSup {p | ∃ m ∈ ensembles (Site L), p = score J K (torus L).edges m / volume L}

theorem Minimizes.pressure (h : Minimizes J K ω) :
    densityEnergy J K ω = -Nematic.pressure J K := by
  symm
  rw [neg_eq_iff_eq_neg]
  apply IsGreatest.csSup_eq
  refine ⟨⟨ω,h.1,rfl⟩,?_⟩
  rintro _ ⟨η,hη,rfl⟩
  exact neg_le_neg (h.2 _ hη)

theorem Ground.price {m : Table (Site L)} (h : Ground J K (torus L).edges m) :
    boxPressure J K L = score J K (torus L).edges m / volume L := by
  apply IsGreatest.csSup_eq
  refine ⟨⟨m,h.1,rfl⟩,?_⟩
  rintro _ ⟨n,hn,rfl⟩
  exact div_le_div_of_nonneg_right (h.2 _ hn) (volume_pos L).le

theorem box_pressure_limit (J K : ℝ) :
    Tendsto (boxPressure J K) atTop (𝓝 (pressure J K)) := by
  choose ψ _ h using fun L => exists_ground J K (torus L).edges
  apply tendsto_of_subseq_tendsto
  intro L hL
  obtain ⟨ω,_,u,hu,hω⟩ := (table_compact Cell).tendsto_subseq
    (x := fun n => averaged (L n) (pureMoments (ψ (L n)))) (fun n => averaged_bound (h _).1)
  have hm := averaged_minimizes (m := fun n => pureMoments (ψ (L (u n))))
    (hL.comp hu.tendsto_atTop) (fun n => h _) hω
  refine ⟨u,?_⟩
  have he := ((continuous_densityEnergy J K).continuousAt.tendsto.comp hω).neg
  simp only [Function.comp_def,averaged_energy,hm.pressure,neg_div,neg_neg] at he
  simpa only [Function.comp_def,fun l => (h l).price] using he

end Nematic
