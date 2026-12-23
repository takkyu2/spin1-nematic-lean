module

public import Nematic.Panel
public import Nematic.Thermodynamics
public import Mathlib.GroupTheory.Perm.ClosureSwap

/-!
# Nonnegative amplitudes and translation invariance without a simplicity assumption
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace Nematic


open scoped ComplexOrder

section Signs

variable {X : Type} [Fintype X] {m : Table X} {J K : ℝ} {E : Bonds X}

theorem gain_dominate (hJK : Interior J K) (h : Rep m) {x y : X} (hne : x ≠ y) :
    gain J K m x y ≤ gain J K (rootState (law m)) x y := by
  rw [show gain J K m x y = _ from gain_jump J K h (pairEmb hne),
    show gain J K (rootState (law m)) x y = _ from gain_jump J K (rep_root _) (pairEmb hne)]
  have he (n : Table X) (hn : Rep n) : (n []).re = ∑ σ, law n σ := by
    obtain ⟨ψ,rfl⟩ := hn
    simp only [family_empty,Complex.ofReal_re,law_family]
    exact Finset.sum_comm
  rw [he m h,he _ (rep_root _), root_law (law_nonneg h)]
  exact add_le_add le_rfl (Finset.sum_le_sum fun u _ =>
    mul_le_mul_of_nonneg_left (jump_dominate h _ _) (hJK.rate_pos u).le)

theorem score_dominate (hJK : Interior J K) (he : Simple E) (h : Rep m) :
    score J K E m ≤ score J K E (rootState (law m)) :=
  Finset.sum_le_sum fun e hE => gain_dominate hJK h (he e hE).1

def modulus (ψ : Wave X) : Wave X := fun σ => ‖ψ σ‖

theorem mass_modulus (ψ : Wave X) : mass (modulus ψ) = mass ψ := by
  simp [mass, modulus]

theorem root_pure (ψ : Wave X) :
    rootState (law (pureMoments ψ)) = pureMoments (modulus ψ) := by
  unfold rootState
  congr 1
  funext σ
  simp [law,panel_pure,rootWave,Complex.conj_mul',← Complex.ofReal_pow,modulus]

theorem eigen_score (J K : ℝ) (m : Table X) (he : Simple E) (ψ : Wave X) :
    (ev ψ (gapOp J K E m)).re = score J K E m * mass ψ - score J K E (pureMoments ψ) := by
  rw [← moment_pure,gap_moment _ _ he _ (rep_pure _)]
  simp [pureMoments,ev_one]

theorem Ground.modulus_eigen (hg : Ground J K E m) (hJK : Interior J K) (he : Simple E)
    {ψ : Wave X} (h : gapOp J K E m *ᵥ ψ = 0) :
    gapOp J K E m *ᵥ modulus ψ = 0 := by
  rw [← quadratic_kernel (hg.positive he),eigen_score J K m he] at h ⊢
  apply le_antisymm
  · rw [mass_modulus,← root_pure]
    linarith only [h,score_dominate hJK he (rep_pure ψ)]
  rw [← eigen_score J K m he]
  exact (hg.positive he).re_dotProduct_nonneg _

omit [Fintype X] in
theorem swap_of_bits [DecidableEq X] {x y : X} (h : x ≠ y) (σ : Config X) :
    σ ∘ Equiv.swap x y = Function.update (Function.update σ x (σ y)) y (σ x) := by
  funext z
  by_cases h₁ : z = x
  · subst z; simp [h]
  by_cases h₂ : z = y
  · subst z; simp
  simp [Equiv.swap_apply_of_ne_of_ne h₁ h₂, h₁, h₂]

theorem swap_action [DecidableEq X] {x y : X} (h : x ≠ y) (ψ : Wave X) (σ : Config X) :
    (swapOp x y *ᵥ ψ) σ = ψ (σ ∘ Equiv.swap x y) := by
  have hu (z : X) (a b : C) (φ : Wave X) :
      (unitOp z (a,b) *ᵥ φ) σ = if σ z = a then φ (Function.update σ z b) else 0 := by
    rw [unitOp_apply]
    congr!
  have hv (z : X) (a b : C) (φ : Wave X) (τ : Config X) :
      (unitOp z (a,b) *ᵥ φ) τ = if τ z = a then φ (Function.update τ z b) else 0 := by
    rw [unitOp_apply]
    congr!
  rw [swap_of_bits h]
  simp [swapOp,Matrix.sum_mulVec,← Matrix.mulVec_mulVec,hu,hv,Function.update_of_ne (Ne.symm h)]

theorem pair_action_nonneg (x y : X) (ψ : Wave X) (σ : Config X) :
    0 ≤ ((pairOp x y *ᵥ modulus ψ) σ).re := by
  simp only [pairOp,Matrix.sum_mulVec,Finset.sum_apply,← Matrix.mulVec_mulVec,unitOp_apply,
    Complex.re_sum]
  exact Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => by
    split_ifs <;> simp [modulus]

theorem Ground.zero_hop [DecidableEq X] (hg : Ground J K E m) (hJK : Interior J K)
    (he : Simple E) {φ : Wave X} (h : gapOp J K E m *ᵥ φ = 0) (σ : Config X) (hz : φ σ = 0)
    (e : X × X) (hE : e ∈ E) : φ (σ ∘ Equiv.swap e.1 e.2) = 0 := by
  have hh := congrFun (hg.modulus_eigen hJK he h) σ
  have hz' : Nematic.modulus φ σ = 0 := by simp [Nematic.modulus,hz]
  simp only [gapOp,hamiltonian, Matrix.add_mulVec,Matrix.smul_mulVec,Pi.add_apply,
    Pi.smul_apply,Matrix.one_mulVec,hz',smul_zero,add_zero,Pi.zero_apply,Matrix.sum_mulVec,
    Finset.sum_apply] at hh
  have hr := congrArg Complex.re hh
  rw [Complex.re_sum,Complex.zero_re] at hr
  have hb (p : X × X) (hp : p ∈ E) :
      ((((J : ℂ) • dotSpin p.1 p.2 - (K : ℂ) • dotSpin p.1 p.2 ^ 2) *ᵥ modulus φ) σ).re =
        -((-J)*‖φ (σ ∘ Equiv.swap p.1 p.2)‖ + (K+J)*((pairOp p.1 p.2 *ᵥ modulus φ) σ).re) := by
    rw [dot_sq (he p hp).1,dot_eq]
    simp only [Matrix.sub_mulVec,Matrix.add_mulVec,Matrix.smul_mulVec,Matrix.one_mulVec,
      Pi.sub_apply,Pi.smul_apply,Pi.add_apply,smul_eq_mul,swap_action (he p hp).1,
      hz',zero_add,Complex.sub_re,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,
      sub_zero]
    change J * ((↑‖φ (σ ∘ Equiv.swap p.1 p.2)‖ : ℂ).re - _) - _ = _
    rw [Complex.ofReal_re]
    ring
  have hn (p : X × X) (hp : p ∈ E) :
      ((((J : ℂ) • dotSpin p.1 p.2 - (K : ℂ) • dotSpin p.1 p.2 ^ 2) *ᵥ modulus φ) σ).re ≤ 0 := by
    rw [hb p hp]
    exact neg_nonpos.mpr (add_nonneg (mul_nonneg hJK.1.le (norm_nonneg _))
      (mul_nonneg hJK.2.le (pair_action_nonneg _ _ _ _)))
  have h0 := (Finset.sum_eq_zero_iff_of_nonpos hn).mp hr e hE
  rw [hb e hE] at h0
  by_contra hne
  linarith only [h0,mul_pos hJK.1 (norm_pos_iff.mpr hne),
    mul_nonneg hJK.2.le (pair_action_nonneg e.1 e.2 φ σ)]

end Signs

section Periodic

variable {X : Type} [Fintype X] {L : ℕ} {J K : ℝ} {m : Table (Site L)}
  {ψ φ : Wave (Site L)}

def move {X : Type} (e : Equiv.Perm X) (ψ : Wave X) : Wave X := fun σ => ψ (σ ∘ e)

def actConfig {X : Type} (e : Equiv.Perm X) : Equiv.Perm (Config X) :=
  Equiv.arrowCongr e.symm (Equiv.refl C)

theorem move_mass (e : Equiv.Perm X) (ψ : Wave X) : mass (move e ψ) = mass ψ :=
  Equiv.sum_comp (actConfig e) (fun σ => ‖ψ σ‖ ^ 2)

theorem move_word (e : Equiv.Perm X) (ψ : Wave X) (w : Word X) (σ : Config X) :
    (wordOp (relabel e w) *ᵥ move e ψ) σ = (wordOp w *ᵥ ψ) (σ ∘ e) := by
  induction w generalizing σ with
  | nil => simp [move]
  | cons z w ih =>
    obtain ⟨x,c⟩ := z
    rw [relabel_cons, wordOp_cons, wordOp_cons, ← Matrix.mulVec_mulVec,
      ← Matrix.mulVec_mulVec, unitOp_apply, unitOp_apply, ih,
      Function.update_comp_eq_of_injective _ e.injective]
    rfl

theorem move_moment (e : Equiv.Perm X) (ψ : Wave X) (w : Word X) :
    pureMoments (move e ψ) (relabel e w) = pureMoments ψ w := by
  simp only [pureMoments, ev, move_word]
  exact Equiv.sum_comp (actConfig e) (fun σ => conj (ψ σ) * (wordOp w *ᵥ ψ) σ)

def translate (L : ℕ) (u : Site L) (ψ : Wave (Site L)) := move (Equiv.addLeft u) ψ

theorem translate_add (L : ℕ) (u v : Site L) (ψ : Wave (Site L)) :
    translate L u (translate L v ψ) = translate L (u+v) ψ := by
  funext σ
  simp [translate, move, Function.comp_def]

theorem translate_score (J K : ℝ) (L : ℕ) (u : Site L) (ψ : Wave (Site L)) :
    score J K (torus L).edges (pureMoments (translate L u ψ)) =
    score J K (torus L).edges (pureMoments ψ) := by
  rw [score_torus,score_torus]
  have ht (x y : Site L) :
      gain J K (pureMoments (translate L u ψ)) (u+x) (u+y) = gain J K (pureMoments ψ) x y := by
    have he : (fun w => pureMoments (translate L u ψ) (relabel (u+·) w)) = pureMoments ψ :=
      funext fun w => move_moment (Equiv.addLeft u) ψ w
    rw [← gain_relabel J K _ (u+·) x y,he]
  conv_lhs => rw [← Equiv.sum_comp (Equiv.addLeft u)]
  simp only [Equiv.coe_addLeft,add_assoc,ht]

theorem Ground.translate (hg : Ground J K (torus L).edges m) (u : Site L)
    (h : gapOp J K (torus L).edges m *ᵥ ψ = 0) :
    gapOp J K (torus L).edges m *ᵥ Nematic.translate L u ψ = 0 := by
  rw [← quadratic_kernel (hg.positive (simple_torus L)),eigen_score _ _ m (simple_torus L)] at h ⊢
  rw [translate_score,show mass (Nematic.translate L u ψ) = mass ψ from move_mass _ _,h]

/-- Site permutations that carry zeros of the wave function into zeros. -/
def preserveZero (φ : Wave (Site L)) : Submonoid (Equiv.Perm (Site L)) where
  carrier := {e | ∀ σ, φ σ = 0 → φ (σ ∘ e) = 0}
  one_mem' := fun _ h => h
  mul_mem' := fun {e _f} he hf σ h => hf (σ ∘ e) (he σ h)

theorem swaps_generate (M : Submonoid (Equiv.Perm (Site L)))
    (hs : ∀ x : Site L, ∀ a : Bool, Equiv.swap x (x + project L (step a)) ∈ M)
    (e : Equiv.Perm (Site L)) : e ∈ M := by
  have hor (n : ℕ) : Equiv.swap 0 ((n : Coord L), (0 : Coord L)) ∈ M := by
    induction n with
    | zero => simpa [show ((0 : Coord L), (0 : Coord L)) = (0 : Site L) from rfl] using
        (show Equiv.swap (0 : Site L) 0 ∈ M by rw [Equiv.swap_self]; exact M.one_mem)
    | succ n ih =>
      apply SubmonoidClass.swap_mem_trans M ih
      simpa [step, project, Prod.mk_add_mk, Nat.cast_succ] using hs ((n : Coord L), 0) false
  have both (i : Coord L) (n : ℕ) : Equiv.swap 0 (i, (n : Coord L)) ∈ M := by
    induction n with
    | zero => simpa [ZMod.natCast_zmod_val] using hor i.val
    | succ n ih =>
      apply SubmonoidClass.swap_mem_trans M ih
      simpa [step, project, Prod.mk_add_mk, Nat.cast_succ] using hs (i, (n : Coord L)) true
  have fromZero (x : Site L) : Equiv.swap 0 x ∈ M := by
    simpa [ZMod.natCast_zmod_val] using both x.1 x.2.val
  induction e using Equiv.Perm.swap_induction_on with
  | one => exact M.one_mem
  | swap_mul e x y _ ih =>
    apply M.mul_mem _ ih
    exact SubmonoidClass.swap_mem_trans M (by rw [Equiv.swap_comm]; exact fromZero x) (fromZero y)

/-- A nonnegative translation-invariant ground vector dominating the original
one in absolute value; no normalization is needed for the eigenvalue equation. -/
def reference (L : ℕ) (ψ : Wave (Site L)) : Wave (Site L) := ∑ u, translate L u (modulus ψ)

theorem Ground.reference_eigen (hg : Ground J K (torus L).edges m) (hJK : Interior J K)
    (h : gapOp J K (torus L).edges m *ᵥ ψ = 0) :
    gapOp J K (torus L).edges m *ᵥ reference L ψ = 0 := by
  rw [reference,Matrix.mulVec_sum]
  exact Finset.sum_eq_zero fun u _ => hg.translate u (hg.modulus_eigen hJK (simple_torus L) h)

theorem reference_invariant (u : Site L) (σ : Config (Site L)) :
    reference L ψ (σ ∘ Equiv.addLeft u) = reference L ψ σ := by
  rw [reference, Finset.sum_apply, Finset.sum_apply]
  have he (v : Site L) : translate L v (modulus ψ) (σ ∘ Equiv.addLeft u) =
      translate L (u + v) (modulus ψ) σ := congrFun (translate_add L u v (modulus ψ)) σ
  simp_rw [he]
  exact Equiv.sum_comp (Equiv.addLeft u) (fun v => translate L v (modulus ψ) σ)

theorem reference_nonzero (σ : Config (Site L)) (h : ψ σ ≠ 0) : reference L ψ σ ≠ 0 := by
  have hp : 0 < (reference L ψ σ).re := by
    rw [reference, Finset.sum_apply, Complex.re_sum]
    apply Finset.sum_pos' (fun _ _ => by simp [translate, move, modulus])
    exact ⟨0, Finset.mem_univ _, by simpa [translate, move, modulus, Function.comp_def] using
      (norm_pos_iff.mpr h)⟩
  exact fun hz => by rw [hz, Complex.zero_re] at hp; exact (lt_irrefl 0) hp

theorem Ground.invariant (hg : Ground J K (torus L).edges m) (hJK : Interior J K)
    (hψ : gapOp J K (torus L).edges m *ᵥ ψ = 0) (u : Site L) : Nematic.translate L u ψ = ψ := by
  have propagate {η} (hη : gapOp J K (torus L).edges m *ᵥ η = 0) (σ : Config (Site L))
      (hz : η σ = 0) : η (σ ∘ Equiv.addLeft u) = 0 := by
    have he (x : Site L) (a : Bool) : Equiv.swap x (x + project L (step a)) ∈ preserveZero η :=
      fun τ hτ => hg.zero_hop hJK (simple_torus L) hη τ hτ (torusEdge L (x,a))
        (by rw [torusEdges]; exact Finset.mem_image_of_mem _ (Finset.mem_univ _))
    exact (show Equiv.addLeft u ∈ preserveZero η from swaps_generate _ he _) σ hz
  funext σ
  change ψ (σ ∘ Equiv.addLeft u) = ψ σ
  by_cases h : ψ σ = 0
  · exact (propagate hψ σ h).trans h.symm
  have he : gapOp J K (torus L).edges m *ᵥ
      (reference L ψ σ • ψ - ψ σ • reference L ψ) = 0 := by
    rw [Matrix.mulVec_sub,Matrix.mulVec_smul,Matrix.mulVec_smul,hψ,
      hg.reference_eigen hJK hψ,smul_zero,smul_zero,sub_zero]
  have hz := propagate he σ (by simp [mul_comm])
  simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, sub_eq_zero, reference_invariant] at hz
  exact mul_left_cancel₀ (reference_nonzero σ h) (hz.trans (mul_comm _ _))

theorem Ground.shift (h : Ground J K (torus L).edges m) (hJK : Interior J K) (u : Site L)
    (w : Word (Site L)) : m (relabel (u+·) w) = m w := by
  obtain ⟨φ,he⟩ := ensemble_family h.1
  have hi (i) := h.invariant hJK (h.support (simple_torus _) he i) u
  rw [he,family,Finset.sum_apply,Finset.sum_apply]
  apply Finset.sum_congr rfl
  intro i _
  have ht := move_moment (Equiv.addLeft u) (φ i) w
  rw [show move (Equiv.addLeft u) (φ i) = φ i from hi i] at ht
  exact ht

theorem Ground.averaged_eq (h : Ground J K (torus L).edges m) (hJK : Interior J K) :
    averaged L m = fun w => m (relabel (project L) w) := by
  funext w
  have he (x : Site L) : m (relabel (shiftMap L x) w) = m (relabel (project L) w) := by
    have hx := h.shift hJK x (relabel (project L) w)
    rw [relabel_comp] at hx
    exact hx
  rw [Nematic.averaged_eq]
  simp only [he, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have hv : (volume L : ℂ) ≠ 0 := by exact_mod_cast (volume_pos L).ne'
  rw [show (Fintype.card (Site L) : ℂ) = (volume L : ℂ) by simp [volume], inv_mul_cancel_left₀ hv]

theorem bulk_minimizes {ω : State} (hJK : Interior J K) (h : Bulk J K ω) : Minimizes J K ω := by
  obtain ⟨l,hl,_,m,hm,hw⟩ := h
  apply averaged_minimizes (m := m) hl hm
  have ht (n) : Ground J K (torus (l n)).edges (m n) := hm n
  simp_rw [fun n => (ht n).averaged_eq hJK]
  exact hw

end Periodic

end Nematic
