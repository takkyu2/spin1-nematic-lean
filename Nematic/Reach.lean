module

public import Nematic.TestEval
public import Nematic.Factor

/-!
# Limits with asymptotically zero total excitation energy
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace Nematic


variable {V : Type} {J K : ℝ} {G : SimpleGraph V} {B : ℕ → Box V}
  {m : Samples B} {ω : Table V} {U : Ultrafilter V}

def low (J K : ℝ) (G : SimpleGraph V) : Set (Table V) := {ω | ∃ (B : ℕ → Box V) (m : Samples B),
  Approximates G B ∧ Near J K B m ∧ Tendsto (fun n w => m n (relabel (B n).p w)) atTop (𝓝 ω)}

theorem Limit.low (h : Limit J K B ω) (ha : Approximates G B) : ω ∈ Nematic.low J K G := by
  obtain ⟨m,hm,hw⟩ := h
  exact ⟨B,m,ha,⟨fun n => (hm n).1,fun _ => 0,tendsto_const_nhds,
    fun n p hp => sub_nonpos.mpr ((hm n).2 p hp)⟩,hw⟩

theorem low_local (h : ω ∈ low J K G) : Local ω := by
  obtain ⟨_,_,ha,hn,hw⟩ := h
  exact hn.1.localState ha.2.1 hw

theorem low_signed (hjk : Interior J K) (hg : G.Connected) (h : ω ∈ low J K G) : Signed ω := by
  obtain ⟨_,_,ha,hn,hw⟩ := h
  exact hn.signed hjk hg ha hw

theorem approx_subseq (ha : Approximates G B) {u : ℕ → ℕ} (hu : Tendsto u atTop atTop) :
    Approximates G (B ∘ u) := by
  obtain ⟨hs,hi,ha,d,hd⟩ := ha
  exact ⟨fun n => hs _,fun x y => hu.eventually (hi x y),
    fun x y h => hu.eventually (ha x y h),d,fun x => hu.eventually (hd x)⟩

theorem low_of_post (ha : Approximates G B) (hm : ∀ n, Rep (m n))
    {e : ℕ → ℝ} (he : Tendsto e atTop (𝓝 0))
    (hg : ∀ n, ∀ p ∈ ensembles (B n).X, score J K (B n).edges p * (m n []).re -
      score J K (B n).edges (m n) ≤ e n)
    (hw : Tendsto (fun n w => m n (relabel (B n).p w)) atTop (𝓝 ω))
    (h0 : 0 < (ω []).re) : (ω []).re⁻¹ • ω ∈ low J K G := by
  have hμ : Tendsto (fun n => (m n []).re) atTop (𝓝 (ω []).re) :=
    Complex.continuous_re.continuousAt.tendsto.comp (tendsto_pi_nhds.mp hw [])
  obtain ⟨N,hN⟩ := eventually_atTop.1 (hμ.eventually (lt_mem_nhds h0))
  let u := fun n : ℕ => n + N
  have hu : Tendsto u atTop atTop := tendsto_add_atTop_nat _
  have hp (n) : 0 < (m (u n) []).re := hN _ (Nat.le_add_left _ _)
  refine ⟨B ∘ u,fun n => (m (u n) []).re⁻¹ • m (u n),approx_subseq ha hu,
    ⟨fun n => (hm _).normalize (hp n),fun n => (m (u n) []).re⁻¹ * e (u n),?_,?_⟩,?_⟩
  · simpa only [mul_zero,Function.comp_apply] using ((hμ.comp hu).inv₀ h0.ne').mul (he.comp hu)
  · intro n p h
    rw [score_scale]
    have hl := mul_le_mul_of_nonneg_left (hg (u n) p h) (inv_nonneg.mpr (hp n).le)
    rw [mul_sub,mul_left_comm,inv_mul_cancel₀ (hp n).ne',mul_one] at hl
    exact hl
  exact ((hμ.comp hu).inv₀ h0.ne').smul (hw.comp hu)

theorem subnormalized_limit (h : ω ∈ low J K G) (ha : Approximates G B)
    (hm : ∀ n, Rep (m n)) {e : ℕ → ℝ} (he : Tendsto e atTop (𝓝 0))
    (hg : ∀ n, ∀ p ∈ ensembles (B n).X, score J K (B n).edges p * (m n []).re -
      score J K (B n).edges (m n) ≤ e n)
    {η : Table V} (hw : Tendsto (fun n w => m n (relabel (B n).p w)) atTop (𝓝 η)) :
    ∃ t : ℝ, 0 ≤ t ∧ ∃ ξ ∈ low J K G, η = t • ξ := by
  have hμ : Tendsto (fun n => (m n []).re) atTop (𝓝 (η []).re) :=
    Complex.continuous_re.continuousAt.tendsto.comp (tendsto_pi_nhds.mp hw [])
  have hn := ge_of_tendsto hμ (Eventually.of_forall fun n => (hm n).weight.2)
  refine ⟨_,hn,?_⟩
  rcases hn.eq_or_lt with heq|hp
  · refine ⟨ω,h,?_⟩
    rw [← heq,zero_smul]
    funext w
    have ht := le_of_tendsto_of_tendsto (tendsto_pi_nhds.mp hw w).norm hμ
      (Eventually.of_forall fun n => (hm n).abs_bound _)
    exact norm_le_zero_iff.mp (ht.trans_eq heq.symm)
  exact ⟨_,low_of_post ha hm he hg hw hp,(smul_inv_smul₀ hp.ne' η).symm⟩

def Consistent (U : Ultrafilter V) (M : Joint V) : Prop :=
  ∀ w i l, Tendsto (fun x => M (w ++ [(x,i)]) l) U (𝓝 (M w (i::l)))

theorem Consistent.push {M : Joint V} (h : Consistent U M) (A : Mat) :
    Consistent U (Nematic.push A M) := by
  intro w i l
  simp only [push_apply,List.cons_append]
  exact tendsto_finsetSum _ fun j _ => (h w i (l ++ [j])).const_mul _

theorem Consistent.scale {M : Joint V} (h : Consistent U M) (c : ℝ) :
    Consistent U (c • M) := fun w i l => (h w i l).const_smul c

theorem Consistent.add {M N : Joint V} (h : Consistent U M) (k : Consistent U N) :
    Consistent U (M+N) := fun w i l => (h w i l).add (k w i l)

theorem Consistent.test {M : Joint V} (h : Consistent U M) (A : Mat) (c d : ℝ) :
    Consistent U (testSquare (Nematic.push A) c d M) := by
  rw [testSquare_apply]
  exact ((h.scale _).add ((h.push A).scale _)).add (((h.push A).push A).scale _)

theorem Consistent.ext {M N : Joint V} (h : Consistent U M) (k : Consistent U N)
    (he : ∀ w, M w [] = N w []) : M = N := by
  funext w l
  induction l generalizing w with
  | nil => exact he w
  | cons i l ih =>
    exact tendsto_nhds_unique ((h w i l).congr (fun x => ih (w ++ [(x,i)]))) (k w i l)

theorem low_rays {M : Joint V} (hc : Consistent U M)
    (hw : ∃ t : ℝ, 0 ≤ t ∧ ∃ η ∈ low J K G, (fun w => M w []) = t • η) :
    M ∈ rays (slab U (low J K G)) := by
  obtain ⟨t,ht,η,hη,h⟩ := hw
  refine ⟨t,ht,remote U η,subset_closedConvexHull (s := remote U '' low J K G) ⟨η,hη,rfl⟩,?_⟩
  have hu : Consistent U (remote U η) := (low_local hη).remote_tendsto U
  exact hc.ext (hu.scale t) (congrFun h)

end Nematic
