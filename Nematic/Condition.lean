module

public import Nematic.Reach

/-!
# Conditioning a graph limit by a Hermitian test at infinity
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace Nematic


variable {V : Type} {J K : ℝ} {G : SimpleGraph V} {B : ℕ → Box V}
  {m : Samples B} {ω : Table V} {U : Ultrafilter V}

theorem approx_injOn (ha : Approximates G B) (F : Finset V) :
    ∀ᶠ n in atTop, Set.InjOn (B n).p F := by
  unfold Set.InjOn
  simpa only [Finset.mem_coe,eventually_all_finset] using
    (show ∀ x ∈ F, ∀ y ∈ F, ∀ᶠ n in atTop, (B n).p x = (B n).p y → x=y from
      fun x _ y _ => ha.2.1 x y)

theorem postTest_limit (ha : Approximates G B) (hm : Normal m)
    (hw : Tendsto (fun n w => m n (relabel (B n).p w)) atTop (𝓝 ω))
    {A : Mat} (hA : Mirror A) (c d : ℝ) {F : Finset V} {w : Word V}
    (hd : ∀ x ∈ F, x ∉ sites w) :
    Tendsto (fun n => post (m n) (testOp (B n).p F A c d) (relabel (B n).p w)) atTop
      (𝓝 (readTest F A c d ω w)) := by
  apply ((continuous_readTest F A c d w).continuousAt.tendsto.comp hw).congr'
  filter_upwards [approx_injOn ha (F ∪ sites w)] with n hn
  symm
  refine post_test (hm.rep n) hA ?_ c d
  intro x hx hh
  rw [sites_relabel] at hh
  obtain ⟨y,hy,he⟩ := Finset.mem_image.mp hh
  exact hd x hx (hn (Finset.mem_union_right _ hy) (Finset.mem_union_left _ hx) he ▸ hy)

theorem exhaust_words (V : Type) [Countable V] :
    ∃ W : ℕ → Finset (Word V), ∀ w, ∀ᶠ n in atTop, w ∈ W n := by
  obtain ⟨f,hf⟩ := exists_surjective_nat (Word V)
  refine ⟨fun n => (Finset.range (n+1)).image f,?_⟩
  intro w
  obtain ⟨k,rfl⟩ := hf w
  filter_upwards [eventually_ge_atTop k] with n hn
  exact Finset.mem_image_of_mem _ (Finset.mem_range.mpr (Nat.lt_succ_of_le hn))

theorem low_stable [Countable V] (J K : ℝ) (G : SimpleGraph V) (hu : Escapes U) :
    Stable U (low J K G) := by
  intro A hA c d ω hω
  have h := low_local hω
  have hc : Consistent U (remote U ω) := h.remote_tendsto U
  apply low_rays (hc.test A c d)
  obtain ⟨B,m,ha,hn,hw⟩ := show ω ∈ low J K G from hω
  obtain ⟨hm,e,he,hg⟩ := hn
  obtain ⟨D,hD⟩ := ha.2.2.2
  obtain ⟨W,hW⟩ := exhaust_words V
  let ε := fun n : ℕ => ((n : ℝ)+1)⁻¹
  have hp (n : ℕ) : 0 < ε n := by unfold ε; positivity
  have hε : Tendsto ε atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (tendsto_atTop_add_const_right _ 1 tendsto_natCast_atTop_atTop)
  choose F hF hh using fun n => hu.captures h A (W n) (n+1) (hp n)
  have hne (n) : (F n).Nonempty := Finset.card_pos.mp (by rw [hF]; omega)
  have ht : Tendsto (fun n => ((F n).card : ℝ)⁻¹) atTop (𝓝 0) := by
    simpa only [hF,Nat.cast_add,Nat.cast_one] using hε
  let P := fun n k => post (m k) (testOp (B k).p (F n) A c d)
  let R := fun n => readTest (F n) A c d ω
  have hchoose (n : ℕ) : ∃ k : ℕ, n ≤ k ∧ Set.InjOn (B k).p (F n) ∧
      (∀ x ∈ F n, (incident (B k).edges ((B k).p x)).card ≤ D) ∧
      ∀ w ∈ W n, dist (R n w) (P n k (relabel (B k).p w)) < ε n := by
    apply Eventually.exists (f := atTop)
    refine (eventually_ge_atTop _).and ((approx_injOn ha _).and
      (((eventually_all_finset _).mpr (fun x _ => hD x)).and ?_))
    refine (eventually_all_finset _).mpr fun w hw' => ?_
    have hl := postTest_limit ha hm hw hA c d (F := F n) (w := w)
      (fun x hx => ((hh n w hw').1 x hx).1)
    exact (Metric.tendsto_nhds.mp hl _ (hp n)).mono fun k hk => by rw [dist_comm]; exact hk
  choose u hu' hi hd hr using hchoose
  have hu0 : Tendsto u atTop atTop := tendsto_atTop_mono hu' tendsto_id
  let q : Samples (B ∘ u) := fun n => P n (u n)
  have hq (n) : Rep (q n) := (hm.rep _).post _
  refine subnormalized_limit hω (approx_subseq ha hu0) hq
    (testCost_limit J K D c d (he.comp hu0) ht) ?_ ?_
  · intro n p hpn
    obtain ⟨ψ,_,hψ⟩ := exists_ground J K (B (u n)).edges
    have hle := test_cost (ha.1 (u n)) hψ (hm _) hA (hg _ _ hψ.1) (hi n) (hd n) (hne n) c d
    exact (sub_le_sub (mul_le_mul_of_nonneg_right
      (hψ.2 p hpn) (hq n).weight.2) le_rfl).trans hle
  refine tendsto_pi_nhds.mpr fun w => ?_
  have hc' : ∀ᶠ n in atTop, captures U ω A (F n) (ε n) w :=
    (hW w).mono fun n hw' => hh n w hw'
  apply (readTest_limit h A c d hne ht hε (fun n => (hp n).le) w hc').congr_dist
  exact squeeze_zero' (Eventually.of_forall fun n => dist_nonneg)
    ((hW w).mono fun n hw' => (hr n w hw').le) hε

end Nematic
