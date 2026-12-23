module

public import Nematic.Cost

/-!
# Phase alignment along finite sequences of local changes
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace Nematic


open Real
variable {V : Type} {B : ℕ → Box V}

abbrev Samples (B : ℕ → Box V) := ∀ n, Table (B n).X
abbrev PermSeq (B : ℕ → Box V) := ∀ n, Equiv.Perm (Config (B n).X)
abbrev LawSeq (B : ℕ → Box V) := ∀ n, Config (B n).X → ℝ

def laws (m : Samples B) : LawSeq B := fun n => law (m n)
def Normal (m : Samples B) := ∀ n, m n ∈ ensembles (B n).X

def Vanish (p k : LawSeq B) :=
  Tendsto (fun n => mean (p n) (k n)) atTop (𝓝 0)

def Walk (m : Samples B) (T : PermSeq B) : Prop :=
  (∀ k : LawSeq B, (∀ n, Test (k n)) → Vanish (laws m) k →
    Vanish (laws m) (fun n => k n ∘ T n)) ∧
  Vanish (laws m) (fun n σ => deviation (m n) σ (T n σ))

def change {X : Type} (x y : X) (u : Move) : Equiv.Perm (Config X) :=
  if h : x ≠ y then exchange (pairEmb h) u else Equiv.refl _

def shifts (B : ℕ → Box V) (x y : V) (u : Move) : PermSeq B :=
  fun n => change ((B n).p x) ((B n).p y) u

def Control {X : Type} [Fintype X] (m : Table X) (f : Bool ↪ X) (u : Move) (c e : ℝ) :=
  ∀ ε ∈ Set.Icc (0:ℝ) 1, jump (adjusted ε m f u) f u - jump m f u ≤ c*ε + e

def Controlled (m : Samples B) (x y : V) (u : Move) :=
  ∃ (c : ℝ) (e : ℕ → ℝ), Tendsto e atTop (𝓝 0) ∧
    ∀ᶠ n in atTop, ∃ h : (B n).p x ≠ (B n).p y, Control (m n) (pairEmb h) u c (e n)

variable {m : Samples B} {T U : PermSeq B} {k : LawSeq B} {x y : V} {u : Move}

theorem Normal.rep (h : Normal m) (n) : Rep (m n) := ensemble_family (h n)
theorem Normal.prob (h : Normal m) (n) : ProbLaw (laws m n) := prob_law (h n)

theorem Vanish.travel {p : LawSeq B} (hv : Vanish p k) (hp : ∀ n, ProbLaw (p n))
    (hk : ∀ n, Test (k n)) (T : PermSeq B) :
    Vanish (fun n => Nematic.travel (p n) (T n)) k := by
  refine squeeze_zero (fun n => mean_nonneg (travel_nonneg _ _) (hk n))
    (fun n => mean_cs (hp n) (hk n) (T n)) ?_
  simpa using (show Tendsto _ _ _ from (Tendsto.sqrt hv).mul_const (√2))

theorem compare_vanish {f g : ℕ → ℝ} {c : ℝ} (hf : ∀ i, 0 ≤ f i) (hg : Tendsto g atTop (𝓝 0))
    (h : ∀ᶠ i in atTop, ∀ δ ∈ Set.Icc (0:ℝ) (1/2), δ / 2 * f i ≤ g i + c * δ^2) :
    Tendsto f atTop (𝓝 0) := by
  refine Metric.tendsto_nhds.mpr fun ε he => ?_
  let δ := min (1/2) (ε/(4*(|c|+1)))
  have hd : 0 < δ := lt_min (by norm_num) (by positivity)
  have hδ : δ ∈ Set.Icc (0:ℝ) (1/2) := ⟨hd.le,min_le_left _ _⟩
  have hu : δ * (4*(|c|+1)) ≤ ε := (le_div_iff₀ (by positivity)).mp (min_le_right _ _)
  filter_upwards [h,hg.eventually (gt_mem_nhds (show 0 < δ*ε/4 by positivity))] with i hi hj
  rw [Real.dist_eq,sub_zero,abs_of_nonneg (hf i),← mul_lt_mul_iff_right₀ hd]
  linarith only [hi δ hδ,show g i < δ*ε/4 from hj,mul_le_mul_of_nonneg_left hu hd.le,
    mul_le_mul_of_nonneg_right (le_abs_self c) (sq_nonneg δ),sq_nonneg δ]

theorem Control.defect {X : Type} [Fintype X] {n : Table X} {f : Bool ↪ X} {c e : ℝ}
    (hc : Control n f u c e) : jump (rootState (law n)) f u - jump n f u ≤ e := by
  have he : blend 0 (law n) f u = law n := by funext σ; simp [blend]
  simpa [adjusted,he] using hc 0 (by norm_num)

theorem Control.transfer {X : Type} [Fintype X] {n : Table X} {f : Bool ↪ X} {c e : ℝ}
    (hc : Control n f u c e) (hn : n ∈ ensembles _) (hd : headPair u ≠ tailPair u)
    {k : Config X → ℝ} (hk : Test k) {δ : ℝ} (hδ : δ ∈ Set.Icc (0:ℝ) (1/2)) :
    δ / 2 * mean (law n) k ≤ (mean (travel (law n) (exchange f u)) k + 4*e) + (4*c+2)*δ^2 := by
  have hb := hc (δ^2) ⟨sq_nonneg _,by nlinarith [hδ.1,hδ.2]⟩
  have hu := compare_mean (prob_law hn) hδ f u hd hk
  unfold profit at hu
  unfold adjusted at hb
  linarith only [hb,hu,jump_dominate (ensemble_family hn) f u]

theorem Controlled.transfer (h : Controlled m x y u) (hn : Normal m)
    (hd : headPair u ≠ tailPair u) (hk : ∀ n, Test (k n))
    (hv : Vanish (fun n => travel (laws m n) (shifts B x y u n)) k) : Vanish (laws m) k := by
  obtain ⟨c,e,he,h⟩ := h
  have ht := Tendsto.add hv (he.const_mul 4)
  rw [mul_zero,add_zero] at ht
  refine compare_vanish (c := 4*c+2) (fun n => mean_nonneg (hn.prob n).nonneg (hk n)) ht ?_
  filter_upwards [h] with n hh
  obtain ⟨hi,hc⟩ := hh
  intro δ hδ
  simp only [shifts,change,dite_eq_left hi]
  exact hc.transfer (hn _) hd (hk n) hδ

theorem change_twice {X : Type} (a b : X) (u : Move) : Function.Involutive (change a b u) := by
  unfold change
  split
  · exact exchange_twice _ _
  · exact fun _ => rfl

theorem Controlled.walk (h : Controlled m x y u) (hn : Normal m)
    (hd : headPair u ≠ tailPair u) : Walk m (shifts B x y u) := by
  constructor
  · intro k hk hv
    apply h.transfer hn hd (fun n σ => hk n _)
    refine Tendsto.congr' ?_ (hv.travel hn.prob hk (shifts B x y u))
    exact Eventually.of_forall fun n => travel_pull _ _ _ (change_twice _ _ _)
  · have hh (n) := deviation_test (hn.rep n) (shifts B x y u n)
    apply h.transfer hn hd hh
    obtain ⟨c,e,he,h⟩ := h
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
      (show Tendsto (fun n => 2 * e n) atTop (𝓝 0) by simpa using he.const_mul 2)
      (Eventually.of_forall fun n => mean_nonneg (travel_nonneg _ _) (hh n)) ?_
    filter_upwards [h] with n hh'
    obtain ⟨hi,hc⟩ := hh'
    simp only [shifts,change,dite_eq_left hi,laws,deviation_weighted (hn.rep n) _ _ hd]
    exact mul_le_mul_of_nonneg_left hc.defect (by norm_num)

theorem walk_id (h : Normal m) : Walk m (fun _ => Equiv.refl _) := by
  refine ⟨fun _ _ hv => hv,?_⟩
  have he (L) : mean (laws m L) (fun σ => deviation (m L) σ σ) = 0 := by
    apply Finset.sum_eq_zero
    intro σ _
    have hm : Rep (m L) := h.rep L
    have hh := deviation_product hm σ σ
    rw [affinityAt,mul_self_sqrt (law_nonneg hm σ)] at hh
    exact hh.trans (sub_self _)
  exact (tendsto_const_nhds (x := (0:ℝ))).congr' (Eventually.of_forall fun L => (he L).symm)

theorem Walk.trans (h : Normal m) (ht : Walk m T) (hu : Walk m U) :
    Walk m (fun L => (T L).trans (U L)) := by
  refine ⟨fun k hk hv => ht.1 (fun L => k L ∘ U L) (fun L σ => hk L (U L σ)) (hu.1 k hk hv),?_⟩
  have hm (L) : Rep (m L) := h.rep L
  have hv := ht.1 (fun L σ => deviation (m L) σ (U L σ)) (fun L => deviation_test (hm L) (U L)) hu.2
  have ht' := ht.2
  unfold Vanish at ht' hv ⊢
  have hz := Tendsto.const_mul (2:ℝ) (Tendsto.add ht' hv)
  rw [add_zero,mul_zero] at hz
  refine squeeze_zero (fun L => mean_nonneg (h.prob L).nonneg (deviation_test (hm L) ((T L).trans (U L)))) ?_ hz
  intro L
  unfold mean
  rw [← Finset.sum_add_distrib,Finset.mul_sum]
  refine Finset.sum_le_sum fun σ _ => ?_
  rw [← mul_add,mul_left_comm (2:ℝ)]
  exact mul_le_mul_of_nonneg_left (deviation_triangle (hm L) _ _ _) ((h.prob L).nonneg σ)

theorem Walk.congr (ht : Walk m T) (he : ∀ᶠ n in atTop, T n = U n) : Walk m U := by
  constructor
  · intro k hk hv
    exact Tendsto.congr' (he.mono fun _ h => by simp only [h]) (ht.1 k hk hv)
  · exact Tendsto.congr' (he.mono fun _ h => by simp only [h]) ht.2

theorem Walk.cover (hn : Normal m) {ι : Type} [Fintype ι] (R : ι → PermSeq B)
    (hr : ∀ i, Walk m (R i)) (hc : ∀ᶠ n in atTop, ∀ σ, ∃ i, T n σ = R i n σ) :
    Walk m T := by
  have aux (v : ∀ n, Config (B n).X → Config (B n).X → ℝ)
      (p : ∀ n σ τ, 0 ≤ v n σ τ)
      (hv : ∀ i, Vanish (laws m) (fun n σ => v n σ (R i n σ))) :
      Vanish (laws m) (fun n σ => v n σ (T n σ)) := by
    have hl := tendsto_finsetSum (Finset.univ : Finset ι) fun i _ =>
      (show Tendsto (fun n => mean (laws m n) (fun σ => v n σ (R i n σ))) atTop (𝓝 0)
        from hv i)
    simp only [Finset.sum_const_zero] at hl
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hl
      (Eventually.of_forall fun n => Finset.sum_nonneg fun σ _ =>
        mul_nonneg ((hn.prob n).nonneg σ) (p n σ _)) ?_
    filter_upwards [hc] with n h
    unfold mean
    rw [Finset.sum_comm (s := Finset.univ (α := ι))]
    apply Finset.sum_le_sum
    intro σ _
    obtain ⟨i,hi⟩ := h σ
    simp only [hi]
    exact Finset.single_le_sum (fun j _ => mul_nonneg ((hn.prob n).nonneg σ) (p n σ (R j n σ)))
      (Finset.mem_univ i)
  refine ⟨fun k hk hv => aux (fun n _ τ => k n τ) (fun n _ τ => (hk n τ).1)
    (fun i => (hr i).1 k hk hv),aux (fun n => deviation (m n)) ?_ (fun i => (hr i).2)⟩
  exact fun n σ τ => sub_nonneg.mpr (abs_le.mp (cosine_bound (hn.rep n) σ τ)).2

end Nematic
