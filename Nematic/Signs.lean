module

public import Nematic.Paths

/-!
# Signs of parity-preserving probes in a local limit
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace Nematic


section Rows

variable {X : Type} [Fintype X] {n : Table X} {T : Equiv.Perm (Config X)}

/-- Each row either vanishes or follows the indicated permutation with weight one. -/
def Follows (A : Op X) (T : Equiv.Perm (Config X)) :=
  ∀ σ, (∀ ψ, (A *ᵥ ψ) σ = 0) ∨ (∀ ψ, (A *ᵥ ψ) σ = ψ (T σ))

theorem Follows.lower (h : Rep n) {A : Op X} (ha : Follows A T) :
    -mean (travel (law n) T) (fun σ => deviation n σ (T σ)) ≤ (moment n A).re := by
  obtain ⟨ψ,rfl⟩ := h
  rw [moment_family,mean,← Finset.sum_neg_distrib]
  simp only [ev,Complex.re_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_le_sum
  intro σ _
  change -(affinityAt (law (family ψ)) σ (T σ) * _) ≤ _
  rw [deviation_product (rep_family _)]
  rcases ha σ with hz|he
  · simp only [hz,mul_zero,Complex.zero_re,Finset.sum_const_zero,neg_nonpos,sub_nonneg]
    exact (Complex.re_le_norm _).trans (panel_bound (rep_family _) _ _)
  · simp only [he,panel_family,Complex.re_sum]
    linarith only [show 0 ≤ affinityAt (law (family ψ)) σ (T σ) from
      travel_nonneg (law (family ψ)) T σ]

theorem follows_pair {i j k : X} (hij : i ≠ j) (hik : i ≠ k) (a b : C) :
    Follows (wordOp [(i,a,b),(j,a,b)])
      (((actConfig (Equiv.swap j k)).trans (change i k (true,a,b))).trans
        (actConfig (Equiv.swap j k))) := by
  intro σ
  simp only [wordOp_cons,wordOp_nil,mul_one,← Matrix.mulVec_mulVec,unitOp_apply,
    Function.update_of_ne (Ne.symm hij)]
  by_cases hi : σ i = a
  · by_cases hj : σ j = a
    · right
      intro ψ
      simp only [hi,hj,ite_true]
      exact congrArg ψ (repaint (b := b) hij hik σ hi hj).symm
    · left; simp [hj]
  · left; simp [hi]

theorem follows_cycle {i j k : X} (hi : i ≠ j) (hj : j ≠ k) (hk : i ≠ k)
    (a b c : C) : Follows (wordOp [(i,a,b),(j,b,c),(k,c,a)])
      ((actConfig (Equiv.swap i j)).trans (actConfig (Equiv.swap j k))) := by
  intro σ
  simp only [wordOp_cons,wordOp_nil,mul_one,← Matrix.mulVec_mulVec,unitOp_apply,
    Function.update_of_ne (Ne.symm hi),Function.update_of_ne (Ne.symm hj),
    Function.update_of_ne (Ne.symm hk)]
  by_cases ha : σ i = a
  · by_cases hb : σ j = b
    · by_cases hc : σ k = c
      · right
        intro ψ
        simp only [ha,hb,hc,ite_true]
        have he := cycle_shift hi hj hk σ
        rw [ha,hb,hc] at he
        exact congrArg ψ he.symm
      · left; simp [hc]
    · left; simp [hb]
  · left; simp [ha]

end Rows

section Alignment

variable {V : Type} {G : SimpleGraph V} {B : ℕ → Box V} {m : Samples B}
  {T : PermSeq B} {x y z : V} {J K : ℝ}

def Realizes (B : ℕ → Box V) (w : Word V) (T : PermSeq B) :=
  ∀ᶠ n in atTop, Follows (wordOp (relabel (B n).p w)) (T n)

theorem Walk.lower (h : Walk m T) (hn : Normal m) {A : ∀ n, Op (B n).X}
    (ha : ∀ᶠ n in atTop, Follows (A n) (T n)) {r : ℂ}
    (hr : Tendsto (fun n => moment (m n) (A n)) atTop (𝓝 r)) : 0 ≤ r.re := by
  have hv := h.2.travel hn.prob (fun n => deviation_test (hn.rep n) (T n)) T
  have he := le_of_tendsto_of_tendsto (Tendsto.neg hv) (Complex.continuous_re.continuousAt.tendsto.comp hr)
    (ha.mono fun n hh => Follows.lower (hn.rep n) hh)
  rwa [neg_zero] at he

theorem Aligned.pair (h : Aligned G m) (hc : G.Connected) (hxy : x ≠ y) (a b : C) :
    ∃ T : PermSeq B, Walk m T ∧ Realizes B [(x,a,b),(y,a,b)] T := by
  obtain ⟨z,hz⟩ := Aligned.neighbor hc hxy
  have hu : Walk m (shifts B x z (true,a,b)) := by
    by_cases he : a = b
    · subst b
      apply (walk_id h.normal).congr
      filter_upwards [h.separate _ _ hz.ne] with n hn
      apply Equiv.ext
      intro σ
      simp [shifts,change,hn,exchange,interchange,headPair,tailPair,localPerm]
    exact h.step hz _ (fun e => he (congrFun e false))
  have hf := h.flip hc y z
  refine ⟨_,Walk.trans h.normal (Walk.trans h.normal hf hu) hf,?_⟩
  filter_upwards [h.separate _ _ hxy,h.separate _ _ hz.ne] with n hn hi
  exact follows_pair hn hi a b

theorem Aligned.cycle (h : Aligned G m) (hc : G.Connected)
    (hxy : x ≠ y) (hyz : y ≠ z) (hxz : x ≠ z) (a b c : C) :
    ∃ T : PermSeq B, Walk m T ∧ Realizes B [(x,a,b),(y,b,c),(z,c,a)] T := by
  refine ⟨_,Walk.trans h.normal (h.flip hc x y) (h.flip hc y z),?_⟩
  filter_upwards [h.separate _ _ hxy,h.separate _ _ hyz,h.separate _ _ hxz] with n hn hi hj
  exact follows_cycle hn hi hj a b c

/-- Bound on the total ground-energy excess across the entire finite graph, prior to dividing by volume. -/
def Near (J K : ℝ) (B : ℕ → Box V) (m : Samples B) :=
  Normal m ∧ ∃ e : ℕ → ℝ, Tendsto e atTop (𝓝 0) ∧
    ∀ n, ∀ p ∈ ensembles (B n).X, score J K (B n).edges p - score J K (B n).edges (m n) ≤ e n

theorem Near.aligned (h : Near J K B m) (hJK : Interior J K) (ha : Approximates G B) :
    Aligned G m := by
  obtain ⟨hm,e,he,hg⟩ := h
  obtain ⟨hs,hi,ha,d,hd⟩ := ha
  have sep (x y : V) (hne : x ≠ y) : ∀ᶠ n in atTop, (B n).p x ≠ (B n).p y :=
    (hi x y).mono fun _ h he => hne (h he)
  refine ⟨hm,sep,?_⟩
  intro x y hxy u hu
  refine Controlled.walk ?_ hm hu
  let r := rate J K u
  have hr : 0 < r := hJK.rate_pos u
  refine ⟨(2*d : ℝ) * (∑ v, rate J K v) / r,fun n => e n / r,by simpa using he.div_const r,?_⟩
  filter_upwards [sep _ _ hxy.ne,ha x y hxy,hd x,hd y] with n hn had hx hy
  refine ⟨hn,?_⟩
  intro ε hε
  have hl := adjusted_le hJK (hm n) hε (hs n) (pairEmb hn) had u d
    (fun b => by cases b; exact hx; exact hy)
  have hh := hg n _ (adjusted_mem (hm n) hε (pairEmb hn) u)
  rw [← mul_le_mul_iff_right₀ hr]
  have ht : r * ((2*d : ℝ) * (∑ v, rate J K v) / r * ε + e n / r) =
      (2*d : ℝ) * (∑ v, rate J K v) * ε + e n := by field_simp
  rw [ht]
  exact hl.trans ((add_le_add hh le_rfl).trans_eq (add_comm _ _))

theorem Near.sign (h : Near J K B m)
    {ω : Table V} (hw : Tendsto (fun n w => m n (relabel (B n).p w)) atTop (𝓝 ω))
    (w : Word V) (ht : ∃ T, Walk m T ∧ Realizes B w T) : 0 ≤ (ω w).re := by
  obtain ⟨T,hT,hR⟩ := ht
  apply hT.lower h.1 (A := fun n => wordOp (relabel (B n).p w)) hR
  simp only [fun n => (Normal.rep h.1 n).word]
  exact tendsto_pi_nhds.mp hw w

end Alignment
end Nematic
