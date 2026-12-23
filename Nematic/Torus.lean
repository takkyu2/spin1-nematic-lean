module

public import Nematic.Ground

/-!
# Square tori, local limits and the variational pressure
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace Nematic


def volume (L : ℕ) : ℝ := Fintype.card (Site L)

section Geometry

variable {X : Type} {ω : State} {L : ℕ}

@[simp] theorem project_add (L : ℕ) (x y : Cell) :
    project L (x + y) = project L x + project L y := by
  ext <;> simp [project]

@[simp] theorem project_zero (L : ℕ) : project L 0 = 0 := by
  ext <;> simp [project]

theorem project_eventually_eq (x y : Cell) :
    ∀ᶠ L in atTop, project L x = project L y → x = y := by
  filter_upwards [eventually_ge_atTop (max (x.1-y.1).natAbs (x.2-y.2).natAbs)] with L hL he
  have aux (a b : ℤ) (hab : (a-b).natAbs ≤ L) (he : (a : Coord L) = b) : a = b := by
    have hz : ((a-b : ℤ) : Coord L) = 0 := by rw [Int.cast_sub, he, sub_self]
    exact sub_eq_zero.mp (Int.eq_zero_of_dvd_of_natAbs_lt_natAbs
      ((ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp hz) (by rw [Int.natAbs_natCast]; omega))
  exact Prod.ext (aux _ _ (le_of_max_le_left hL) (congrArg Prod.fst he))
    (aux _ _ (le_of_max_le_right hL) (congrArg Prod.snd he))

theorem project_eventually_injective [Fintype X] (f : X ↪ Cell) :
    ∀ᶠ L in atTop, Function.Injective (project L ∘ f) := by
  have h : ∀ᶠ L in atTop, ∀ i j, project L (f i) = project L (f j) → f i = f j :=
    eventually_all.mpr fun i => eventually_all.mpr fun j => project_eventually_eq _ _
  exact h.mono fun L hL i j hij => f.injective (hL i j hij)

theorem volume_eq (L : ℕ) : volume L = (L + 3 : ℝ) ^ 2 := by
  simp [volume, Site, Coord, Fintype.card_prod, ZMod.card, sq]

theorem volume_pos (L : ℕ) : 0 < volume L := by rw [volume_eq]; positivity

theorem coord_one (L : ℕ) : (1 : Coord L) ≠ 0 := by
  intro h
  have he := congrArg ZMod.val h
  rw [ZMod.val_one'' (by omega), ZMod.val_zero] at he
  omega

theorem neighbor_ne (L : ℕ) (x : Site L) (a : Bool) : x ≠ x + project L (step a) := by
  have hs : project L (step a) ≠ 0 := by
    cases a <;> simp [step, project, Prod.ext_iff, coord_one]
  exact fun h => hs (add_left_cancel ((h.symm).trans (add_zero x).symm))

def liftSite (L : ℕ) : Site L ↪ Cell where
  toFun x := (x.1.val, x.2.val)
  inj' := by
    intro x y h
    exact Prod.ext (ZMod.val_injective _ (Int.ofNat_inj.mp (congrArg Prod.fst h)))
      (ZMod.val_injective _ (Int.ofNat_inj.mp (congrArg Prod.snd h)))

def last (L : ℕ) : Coord L := (L + 2 : ℕ)

theorem next_val (i : Coord L) (h : i ≠ last L) : (i+1).val = i.val + 1 := by
  have hi := i.val_lt
  have he : i.val ≠ L + 2 := fun he => h (by rw [last, ← he, ZMod.natCast_zmod_val])
  rw [ZMod.val_add, ZMod.val_one'' (by omega), Nat.mod_eq_of_lt (by omega)]

def seam (L : ℕ) (x : Site L) (a : Bool) := (if a then x.2 else x.1) = last L

theorem off_seam (x : Site L) (a : Bool) (h : ¬seam L x a) :
    liftSite L (x + project L (step a)) = liftSite L x + step a := by
  cases a
  · have hi : x.1 ≠ last L := h
    simp only [liftSite, Function.Embedding.coeFn_mk, project, step, Bool.false_eq_true,
      ite_false, Int.cast_zero, Int.cast_one, Prod.mk_add_mk, Prod.fst_add,
      Prod.snd_add, add_zero, next_val _ hi, Nat.cast_add, Nat.cast_one]
  · have hi : x.2 ≠ last L := h
    simp only [liftSite, Function.Embedding.coeFn_mk, project, step, ite_true, Int.cast_zero, Int.cast_one, Prod.mk_add_mk, Prod.fst_add,
      Prod.snd_add, add_zero, next_val _ hi, Nat.cast_add, Nat.cast_one]

theorem seam_sum (a : Bool) (c : ℝ) :
    (∑ x, if seam L x a then c else 0) = (L + 3 : ℝ) * c := by
  rw [Fintype.sum_prod_type]
  cases a
  · rw [Finset.sum_comm]
    simp [seam, Coord, ZMod.card]
  · simp [seam, Coord, ZMod.card]


def torusEdge (L : ℕ) (z : Site L × Bool) : Site L × Site L :=
  (z.1,z.1 + project L (step z.2))

theorem torusEdges (L : ℕ) : (torus L).edges = Finset.univ.image (torusEdge L) := rfl

theorem torusEdge_injective (L : ℕ) : Function.Injective (torusEdge L) := by
  rintro ⟨x,a⟩ ⟨y,b⟩ he
  have e : x = y := congrArg Prod.fst he
  subst y
  have hf : project L (step a) = project L (step b) := add_left_cancel
    (show x + project L (step a) = x + project L (step b) from congrArg Prod.snd he)
  cases a <;> cases b <;> simp_all [step, project, Prod.ext_iff, coord_one]

theorem two_ne (L : ℕ) : (1 : Coord L) + 1 ≠ 0 := by
  intro h
  have he := congrArg ZMod.val h
  rw [ZMod.val_add, ZMod.val_one'' (by omega), ZMod.val_zero, Nat.mod_eq_of_lt (by omega)] at he
  omega

theorem simple_torus (L : ℕ) : Simple (torus L).edges := by
  rw [torusEdges]
  intro e he
  obtain ⟨⟨x,a⟩,_,rfl⟩ := Finset.mem_image.mp he
  refine ⟨neighbor_ne L x a,?_⟩
  intro hh
  obtain ⟨⟨y,b⟩,_,hf⟩ := Finset.mem_image.mp hh
  have hy : y = x + project L (step a) := congrArg Prod.fst hf
  have hx : y + project L (step b) = x := congrArg Prod.snd hf
  rw [hy,add_assoc] at hx
  have hz := add_left_cancel (hx.trans (add_zero x).symm)
  cases a <;> cases b <;> simp [step,project,Prod.ext_iff,coord_one,two_ne] at hz

theorem edge_count (L : ℕ) : (torus L).edges.card = (L+3)^2 * 2 := by
  rw [torusEdges, Finset.card_image_of_injective _ (torusEdge_injective _)]
  simp [Site,Coord,ZMod.card,sq]

theorem mem_incident {Y : Type} {E : Bonds Y} {x : Y} {e : Y × Y} :
    e ∈ incident E x ↔ e ∈ E ∧ (e.1 = x ∨ e.2 = x) := Finset.mem_filter

theorem torus_degree (L : ℕ) (x : Site L) :
    (incident (torus L).edges x).card ≤ 4 := by
  let star := Finset.univ.image fun z : Bool × Bool =>
    torusEdge L ((if z.1 then x - project L (step z.2) else x),z.2)
  have he : incident (torus L).edges x ⊆ star := by
    intro e he
    obtain ⟨h,hx⟩ := mem_incident.mp he
    obtain ⟨⟨y,b⟩,_,rfl⟩ := Finset.mem_image.mp h
    rcases hx with hx|hx
    · exact Finset.mem_image.mpr ⟨(false,b),Finset.mem_univ _,by
        change y = x at hx
        simp [hx,torusEdge]⟩
    · exact Finset.mem_image.mpr ⟨(true,b),Finset.mem_univ _,by
        change y + project L (step b) = x at hx
        simp [← hx,torusEdge]⟩
  exact (Finset.card_le_card he).trans (Finset.card_image_le.trans (by simp))

theorem score_torus (J K : ℝ) (L : ℕ) (m : Table (Site L)) :
    score J K (torus L).edges m = ∑ x, ∑ a, gain J K m x (x + project L (step a)) := by
  rw [score,torusEdges,Finset.sum_image (torusEdge_injective L).injOn,Fintype.sum_prod_type]
  rfl

theorem square_map (L : ℕ) : square L = Finset.univ.map (liftSite L) := by
  rw [Finset.map_eq_image]
  rfl

theorem square_card (L : ℕ) : (square L).card = (L+3)^2 := by
  rw [square_map,Finset.card_map]
  simp [Site,Coord,ZMod.card,sq]

theorem square_nonempty (L : ℕ) : (square L).Nonempty := by
  rw [← Finset.card_pos,square_card]
  positivity

theorem bulk_local {J K : ℝ} (h : Bulk J K ω) : Local ω := by
  obtain ⟨L,hL,_,hb⟩ := h
  exact hb.localState (fun x y => hL.eventually (project_eventually_eq x y))

theorem exists_bulk (J K : ℝ) : ∃ ω, Bulk J K ω := by
  let L := fun n : ℕ => 2*n+1
  obtain ⟨u,ω,hu,h⟩ := exists_limit J K (torus ∘ L)
  have hL : Tendsto L atTop atTop := tendsto_atTop_mono (fun n => show n ≤ L n by
    unfold L; omega) tendsto_id
  exact ⟨ω,L ∘ u,hL.comp hu.tendsto_atTop,fun n => ⟨u n+2,by simp [L]; omega⟩,h⟩

end Geometry

section Averaging

variable {X : Type} {ω : State}

def Invariant (ω : State) : Prop :=
  ∀ x : Cell, ∀ w, ω (relabel (x + ·) w) = ω w

theorem limit_invariant {ι : Type} {l : Filter ι} [l.NeBot] {m : ι → State}
    (h : Tendsto m l (𝓝 ω)) (hi : ∀ᶠ i in l, Invariant (m i)) : Invariant ω := by
  intro x w
  exact tendsto_nhds_unique_of_eventuallyEq (tendsto_pi_nhds.mp h _)
    (tendsto_pi_nhds.mp h w) (hi.mono fun i hi => hi x w)

theorem limit_local {ι : Type} {l : Filter ι} [l.NeBot] {m : ι → State}
    (h : Tendsto m l (𝓝 ω)) (hl : ∀ (X : Type) [Fintype X] (f : X ↪ Cell),
    ∀ᶠ i in l, (fun w => m i (relabel f w)) ∈ ensembles X) : Local ω := by
  intro X inst f
  exact isClosed_closedConvexHull.mem_of_tendsto ((continuous_relabel f).continuousAt.tendsto.comp h)
    (hl X f)

def shiftMap (L : ℕ) (x : Site L) (y : Cell) := x + project L y

def averaged (L : ℕ) (m : Table (Site L)) : State :=
  ∑ x : Site L, (volume L)⁻¹ • (fun w => m (relabel (shiftMap L x) w))

theorem averaged_eq (L : ℕ) (ψ : Table (Site L)) (w : Word Cell) :
    averaged L ψ w = (volume L : ℂ)⁻¹ * ∑ x, ψ (relabel (shiftMap L x) w) := by
  simp [averaged, Finset.sum_apply, Complex.real_smul, Finset.mul_sum]

theorem sum_weight (L : ℕ) : ∑ _x : Site L, (volume L)⁻¹ = 1 := by
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  exact mul_inv_cancel₀ (volume_pos L).ne'

theorem averaged_invariant (L : ℕ) (ψ : Table (Site L)) : Invariant (averaged L ψ) := by
  intro y w
  simp only [averaged_eq]
  apply congrArg ((volume L : ℂ)⁻¹ * ·)
  have he (x : Site L) : shiftMap L x ∘ (y + ·) = shiftMap L (x + project L y) := by
    funext z
    simp [shiftMap, add_assoc]
  simp_rw [relabel_comp, he]
  simpa only [Equiv.coe_addRight] using Equiv.sum_comp (Equiv.addRight (project L y))
    (fun x => ψ (relabel (shiftMap L x) w))

theorem averaged_bound {L : ℕ} {m : Table (Site L)} (h : m ∈ ensembles _) :
    averaged L m ∈ unitTables Cell := by
  have hconv : Convex ℝ (unitTables Cell) := convex_pi (fun _ _ => convex_closedBall _ _)
  apply hconv.sum_mem (fun _ _ => (inv_nonneg.mpr (volume_pos L).le)) (sum_weight L)
  intro x _ w _
  rw [Metric.mem_closedBall,dist_zero_right]
  exact ensemble_bound h _

theorem averaged_restrict [Fintype X] (f : X ↪ Cell) {L : ℕ} {m : Table (Site L)}
    (h : m ∈ ensembles _) (hf : Function.Injective (project L ∘ f)) :
    (fun w => averaged L m (relabel f w)) ∈ ensembles X := by
  have eq : (fun w => averaged L m (relabel f w)) =
      ∑ x : Site L, (volume L)⁻¹ • (fun w => m (relabel (shiftMap L x ∘ f) w)) := by
    funext w
    simp [averaged, Finset.sum_apply, relabel_comp]
  rw [eq]
  apply convex_closedConvexHull.sum_mem (fun _ _ => inv_nonneg.mpr (volume_pos L).le) (sum_weight L)
  intro x _
  let g : X ↪ Site L := ⟨shiftMap L x ∘ f, fun _ _ hij => hf (add_left_cancel hij)⟩
  exact (Rep.restrict (ensemble_family h) g).normal (ensemble_empty h)

theorem averaged_limit {L : ℕ → ℕ} {m : ∀ n, Table (Site (L n))}
    (hL : Tendsto L atTop atTop) (hm : ∀ n, m n ∈ ensembles _)
    (h : Tendsto (fun n => averaged (L n) (m n)) atTop (𝓝 ω)) : TI ω := by
  refine ⟨limit_local h ?_, limit_invariant h (Eventually.of_forall fun n => averaged_invariant _ _)⟩
  intro X _ f
  exact (hL.eventually (project_eventually_injective f)).mono fun n hn =>
    averaged_restrict f (hm n) hn

theorem continuous_densityEnergy (J K : ℝ) : Continuous (densityEnergy J K) :=
  (continuous_finsetSum _ fun a _ => continuous_gain J K 0 (step a)).neg

theorem gain_averaged (J K : ℝ) (L : ℕ) (m : Table (Site L)) (v : Cell) :
    gain J K (averaged L m) 0 v =
      (∑ x, gain J K m x (x + project L v)) / volume L := by
  simp only [gain, averaged_eq, relabel_cons, relabel_nil, shiftMap, project_zero, add_zero,
    ← Complex.ofReal_inv, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul,
    sub_zero, Complex.re_sum,div_eq_inv_mul]
  simp only [Finset.sum_add_distrib, Finset.mul_sum,mul_add]
  apply congrArg₂ (· + ·)
  · exact Finset.sum_congr rfl fun x _ => by ring
  apply congrArg₂ (· + ·)
  · rw [Finset.sum_comm (s := Finset.univ (α := Site L))]
    exact Finset.sum_congr rfl fun a _ => by
      rw [Finset.sum_comm (s := Finset.univ (α := Site L))]
      exact Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun x _ => by ring
  · rw [Finset.sum_comm (s := Finset.univ (α := Site L))]
    exact Finset.sum_congr rfl fun a _ => by
      rw [Finset.sum_comm (s := Finset.univ (α := Site L))]
      exact Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun x _ => by ring

theorem averaged_energy (J K : ℝ) (L : ℕ) (m : Table (Site L)) :
    densityEnergy J K (averaged L m) = -score J K (torus L).edges m / volume L := by
  rw [densityEnergy,score_torus,Finset.sum_comm,neg_div]
  simp only [gain_averaged,← Finset.sum_div]

end Averaging
end Nematic
