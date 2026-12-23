module

public import Nematic.Dipole

/-!
# Positive functionals and remote projection tests
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace Nematic


variable {V X : Type} [Fintype X] {ω η : Table V} {m : Table X}

theorem Rep.closed_limit {ι : Type} {l : Filter ι} [l.NeBot] {f : ι → Table X}
    (h : Tendsto f l (𝓝 m)) (hf : ∀ᶠ i in l, Rep (f i)) : Rep m := by
  have hu := tendsto_pi_nhds.mp h []
  have ht := Complex.continuous_re.continuousAt.tendsto.comp hu
  have hn := ge_of_tendsto ht (hf.mono fun _ hr => hr.weight.2)
  rcases hn.eq_or_lt with he|he
  · have hz : m = 0 := by
      funext w
      have hb := le_of_tendsto_of_tendsto (tendsto_pi_nhds.mp h w).norm ht
        (hf.mono fun _ hr => hr.abs_bound w)
      exact norm_le_zero_iff.mp (hb.trans_eq he.symm)
    rw [hz]
    simpa only [zero_smul] using (rep_pure (0 : Wave X)).scale (le_refl (0:ℝ))
  have hL : (m []).re⁻¹ • m ∈ ensembles X := by
    apply isClosed_closedConvexHull.mem_of_tendsto ((ht.inv₀ he.ne').smul h)
    filter_upwards [hf,ht.eventually (lt_mem_nhds he)] with i hr hi
    exact hr.normalize hi
  have hr : Rep ((m []).re⁻¹ • m) := ensemble_family hL
  simpa only [smul_inv_smul₀ he.ne'] using hr.scale he.le

def Valid (ω : Table V) := ∀ (X : Type) [Fintype X] (f : X ↪ V),
  Rep (fun w => ω (relabel f w))

theorem Local.valid (h : Local ω) : Valid ω := fun _ _ f => ensemble_family (h _ f)

theorem Valid.add (h : Valid ω) (k : Valid η) : Valid (ω+η) :=
  fun _ _ f => (h _ f).add (k _ f)

theorem Valid.scale (h : Valid ω) {c : ℝ} (hc : 0 ≤ c) : Valid (c • ω) :=
  fun _ _ f => (h _ f).scale hc

theorem Valid.weight (h : Valid ω) : ω [] = ((ω []).re : ℂ) ∧ 0 ≤ (ω []).re :=
  (h _ (inPatch ∅)).weight

theorem Valid.bound (h : Valid ω) (w : Word V) : ‖ω w‖ ≤ (ω []).re := by
  obtain ⟨v,hv⟩ := local_word (F := sites w) (w := w) (Finset.Subset.refl _)
  rw [← hv]
  exact (h _ _).abs_bound v

theorem Valid.zero (h : Valid ω) (hz : (ω []).re = 0) : ω = 0 := by
  funext w
  exact norm_le_zero_iff.mp ((h.bound w).trans_eq hz)

theorem Valid.normalize (h : Valid ω) (hp : 0 < (ω []).re) : Local ((ω []).re⁻¹ • ω) :=
  fun _ _ f => (h _ f).normalize hp

theorem Valid.trace (h : Valid ω) (x : V) (w : Word V) :
    ∑ a : C, ω (w ++ [(x,a,a)]) = ω w := by
  rcases h.weight.2.eq_or_lt with he|he
  · simp [h.zero he.symm]
  have hf := (h.normalize he).trace x w
  simp only [Pi.smul_apply,← Finset.smul_sum] at hf
  exact smul_right_injective ℂ (inv_ne_zero he.ne') hf

def effect (A : Mat) := (1/2 : ℂ) • ((1 : Mat) + A)

theorem effect_proj {A : Mat} (h : Mirror A) :
    (effect A)ᴴ = effect A ∧ effect A * effect A = effect A := by
  constructor
  · simp [effect,Matrix.conjTranspose_smul,h.1]
  · simp only [effect,smul_mul_assoc,mul_smul_comm,add_mul,mul_add,h.2,mul_one,one_mul]
    module

theorem tailAt_pos {P : Mat} (hp : Pᴴ = P ∧ P * P = P)
    (h : Valid ω) (f : X ↪ V) {x : V} (hx : x ∉ Set.range f) :
    Rep (fun w => tailAt ω x P (relabel f w)) := by
  let g : X ↪ Option X := ⟨some,Option.some_injective _⟩
  let j : Option X ↪ V := ⟨(Option.elim · x f), by
    intro a b he
    cases a <;> cases b
    · rfl
    · exact (hx ⟨_,he.symm⟩).elim
    · exact (hx ⟨_,he⟩).elim
    · exact congrArg some (f.injective he)⟩
  let n : Table (Option X) := fun u => ω (relabel j u)
  have hr : Rep n := h _ j
  have ht : (fun w => tailAt ω x P (relabel f w)) =
      fun w => post n (put none P) (relabel g w) := by
    funext w
    have hd : none ∉ sites (relabel g w) := by
      rw [sites_relabel]
      simp [g]
    have hc : Commute (put none P) (wordOp (relabel g w)) := by
      apply Commute.sum_left
      exact fun i _ => (unitOp_word i hd).smul_left _
    rw [post,act,put_adj,hp.1,hc.eq,mul_assoc,← put_mul,hp.2]
    have hu (i : Ind) : moment n (wordOp (relabel g w) * unitOp none i) =
        ω (relabel f w ++ [(x,i)]) := by
      have e := hr.word (relabel g w ++ [(none,i)])
      rw [wordOp_append,wordOp_cons,wordOp_nil,mul_one] at e
      rw [e]
      simp only [n,relabel_append,relabel_cons,relabel_nil,relabel_comp]
      rfl
    simp only [tailAt,put,Finset.mul_sum,mul_smul_comm,moment_sum,moment_smul,hu]
  rw [ht]
  exact (hr.post _).restrict _

def atInfinity (U : Ultrafilter V) (A : Mat) (ω : Table V) : Table V :=
  fun w => limUnder (U : Filter V) fun x => tailAt ω x A w

theorem Valid.infinity (h : Valid ω) (U : Ultrafilter V) (A : Mat) (w : Word V) :
    Tendsto (fun x => tailAt ω x A w) U (𝓝 (atInfinity U A ω w)) := by
  let f := fun x => tailAt ω x A w
  have hb : Metric.closedBall (0 : ℂ) (size A * (ω []).re) ∈ U.map f := by
    change ∀ᶠ x in U, f x ∈ Metric.closedBall (0 : ℂ) _
    exact Eventually.of_forall fun x => by simpa [f] using tailAt_bound h.bound x A w
  obtain ⟨z,_,he⟩ := (isCompact_closedBall (0 : ℂ) _).ultrafilter_le_nhds' _ hb
  have ht : Tendsto f U (𝓝 z) := he
  rw [atInfinity,ht.limUnder_eq]
  exact ht

theorem Valid.project {U : Ultrafilter V} (h : Valid ω) (hu : Escapes U)
    {A : Mat} (ha : Mirror A) : Valid (atInfinity U (effect A) ω) := by
  intro X _ f
  refine Rep.closed_limit (f := fun x w => tailAt ω x (effect A) (relabel f w))
    (tendsto_pi_nhds.mpr fun w => h.infinity U _ _) ?_
  have hf : ∀ᶠ x in U, x ∉ Set.range f :=
    hu (show ∀ᶠ x in cofinite, x ∉ Set.range f from (Set.finite_range f).compl_mem_cofinite)
  exact hf.mono fun _ he => tailAt_pos (effect_proj ha) h f he

end Nematic
