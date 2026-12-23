module

public import Nematic.Ground

/-!
# Color configurations, density kernels, and the two elementary transitions
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace Nematic

section Restrictions
variable {X Y Z : Type}

def pull (f : X ↪ Y) (m : Table Y) : Table X := fun w => m (relabel f w)

@[simp] theorem pull_apply (f : X ↪ Y) (m : Table Y) (w : Word X) :
    pull f m w = m (relabel f w) := rfl

theorem pull_comp (f : X ↪ Y) (g : Y ↪ Z) (m : Table Z) :
    pull f (pull g m) = pull (f.trans g) m := by
  funext w; simp only [pull_apply,relabel_comp]; rfl

theorem Local.rep {m : Table Y} (h : Local m) [Fintype X] (f : X ↪ Y) : Rep (pull f m) :=
  ensemble_family (h _ f)

end Restrictions

section Panel


variable {X Y : Type} [Fintype X] [Fintype Y] {m : Table X}

def rowUnit (σ τ : Config X) : Op X := wordOp (matrixWord σ τ)

def panel (m : Table X) (σ τ : Config X) : ℂ :=
  m (matrixWord σ τ)

def law (m : Table X) (σ : Config X) := (panel m σ σ).re

theorem panel_moment (h : Rep m) (σ τ : Config X) :
    panel m σ τ = moment m (rowUnit σ τ) := (h.word _).symm

theorem moment_panel (m : Table X) (A : Op X) :
    moment m A = ∑ σ, ∑ τ, A σ τ * panel m σ τ := rfl

theorem panel_pure (ψ : Wave X) (σ τ : Config X) :
    panel (pureMoments ψ) σ τ = conj (ψ σ) * ψ τ := by
  simp [panel,pureMoments,ev,unit_action,mul_ite]

theorem panel_family {ι : Type} [Fintype ι] (ψ : ι → Wave X) (σ τ : Config X) :
    panel (family ψ) σ τ = ∑ i, conj (ψ i σ) * ψ i τ := by
  change family ψ _ = _
  rw [family,Finset.sum_apply]
  exact Finset.sum_congr rfl fun i _ => panel_pure _ _ _

theorem law_family {ι : Type} [Fintype ι] (ψ : ι → Wave X) (σ : Config X) :
    law (family ψ) σ = ∑ i, ‖ψ i σ‖ ^ 2 := by
  simp only [law,panel_family,Complex.re_sum,Complex.conj_mul',← Complex.ofReal_pow,
    Complex.ofReal_re]

theorem law_nonneg (h : Rep m) (σ : Config X) : 0 ≤ law m σ := by
  obtain ⟨ψ,rfl⟩ := h
  rw [law_family]
  exact Finset.sum_nonneg fun i _ => sq_nonneg _

theorem law_complex (h : Rep m) (σ : Config X) : (law m σ : ℂ) = panel m σ σ := by
  obtain ⟨ψ,rfl⟩ := h
  simp only [law_family,panel_family,Complex.conj_mul',Complex.ofReal_sum,Complex.ofReal_pow]

theorem panel_conj (h : Rep m) (σ τ : Config X) : conj (panel m σ τ) = panel m τ σ := by
  obtain ⟨ψ,rfl⟩ := h
  simp only [panel_family,map_sum,map_mul,starRingEnd_self_apply,mul_comm]

theorem law_sum (h : m ∈ ensembles X) : ∑ σ, law m σ = 1 := by
  obtain ⟨ψ,rfl⟩ := ensemble_family h
  have he := ensemble_empty h
  rw [family_empty] at he
  have hw : ∑ i, mass (ψ i) = 1 := by exact_mod_cast he
  simp only [law_family]
  rw [Finset.sum_comm, ← hw]
  rfl

theorem panel_bound (h : Rep m) (σ τ : Config X) :
    ‖panel m σ τ‖ ≤ Real.sqrt (law m σ) * Real.sqrt (law m τ) := by
  obtain ⟨ψ,rfl⟩ := h
  rw [panel_family,law_family,law_family]
  refine (norm_sum_le _ _).trans ?_
  simp only [norm_mul,Complex.norm_conj]
  exact Real.sum_mul_le_sqrt_mul_sqrt _ _ _

theorem rowUnit_entry (σ τ i j : Config X) :
    rowUnit σ τ i j = if i=σ ∧ j=τ then 1 else 0 := unit_entry _ _ _ _

theorem rowUnit_adj (σ τ : Config X) : (rowUnit σ τ)ᴴ = rowUnit τ σ := by
  ext α β
  simp [Matrix.conjTranspose_apply,rowUnit,unit_entry,and_comm]

def rootWave (p : Config X → ℝ) : Wave X :=
  fun α => Real.sqrt (p α)

def rootState (p : Config X → ℝ) := pureMoments (rootWave p)

theorem root_panel (p : Config X → ℝ) (σ τ : Config X) :
    panel (rootState p) σ τ = ((Real.sqrt (p σ) * Real.sqrt (p τ) : ℝ) : ℂ) := by
  simp [rootState,panel_pure,rootWave]

theorem root_law {p : Config X → ℝ} (hp : ∀ σ, 0 ≤ p σ) : law (rootState p) = p := by
  funext σ
  rw [law,root_panel,Complex.ofReal_re,Real.mul_self_sqrt (hp σ)]

theorem root_mass {p : Config X → ℝ} (hp : ∀ σ, 0 ≤ p σ) : mass (rootWave p) = ∑ σ, p σ := by
  rw [mass]
  simp [rootWave,abs_of_nonneg (Real.sqrt_nonneg _),Real.sq_sqrt (hp _)]

theorem root_ensemble {p : Config X → ℝ} (hp : ∀ σ, 0 ≤ p σ) (hu : ∑ σ, p σ = 1) :
    rootState p ∈ ensembles X := pure_ensemble ((root_mass hp).trans hu)

end Panel

section Patch

variable {X Y Z : Type}

def patch (f : X ↪ Y) (σ : Config Y) (a : Config X) : Config Y :=
  fun y => if h : ∃ x, f x = y then a h.choose else σ y

@[simp] theorem patch_in (f : X ↪ Y) (σ : Config Y) (a : Config X) (i : X) :
    patch f σ a (f i) = a i := by
  have h : ∃ j, f j = f i := ⟨i,rfl⟩
  simp only [patch,dite_eq_left h,f.injective h.choose_spec]

theorem patch_out {f : X ↪ Y} (σ : Config Y) (a : Config X) {i} (hi : i ∉ Set.range f) :
    patch f σ a i = σ i := dite_eq_right hi

@[simp] theorem patch_comp (f : X ↪ Y) (σ : Config Y) (a : Config X) : patch f σ a ∘ f = a :=
  funext (patch_in f σ a)

@[simp] theorem patch_id (f : X ↪ Y) (σ : Config Y) : patch f σ (σ ∘ f) = σ := by
  funext i
  by_cases hi : i ∈ Set.range f
  · obtain ⟨x,rfl⟩ := hi
    rw [patch_in]; rfl
  exact patch_out σ _ hi

@[simp] theorem patch_patch (f : X ↪ Y) (σ : Config Y) (a b : Config X) :
    patch f (patch f σ a) b = patch f σ b := by
  funext i
  unfold patch
  split <;> rfl

theorem patch_commute {f : X ↪ Z} {g : Y ↪ Z} (h : ∀ i j, f i ≠ g j)
    (σ : Config Z) (a : Config X) (b : Config Y) :
    patch f (patch g σ b) a = patch g (patch f σ a) b := by
  funext k
  by_cases hk : k ∈ Set.range f
  · obtain ⟨i,rfl⟩ := hk
    rw [patch_in,patch_out _ _ (show f i ∉ Set.range g from fun ⟨j,he⟩ => h i j he.symm),
      patch_in]
  by_cases hl : k ∈ Set.range g
  · obtain ⟨j,rfl⟩ := hl
    rw [patch_out _ _ hk,patch_in,patch_in]
  rw [patch_out _ _ hk,patch_out _ _ hl,patch_out _ _ hl,patch_out _ _ hk]

theorem patch_away {f : X ↪ Z} {g : Y ↪ Z} (h : ∀ i j, f i ≠ g j)
    (σ : Config Z) (a : Config X) : patch f σ a ∘ g = σ ∘ g :=
  funext fun j => patch_out σ a (fun ⟨i,he⟩ => h i j he)

def localPerm (f : X ↪ Y) (p : Equiv.Perm (Config X)) : Equiv.Perm (Config Y) where
  toFun σ := patch f σ (p (σ ∘ f))
  invFun σ := patch f σ (p.symm (σ ∘ f))
  left_inv σ := by simp
  right_inv σ := by simp

@[simp] theorem localPerm_comp (f : X ↪ Y) (p : Equiv.Perm (Config X)) (σ) :
    localPerm f p σ ∘ f = p (σ ∘ f) := patch_comp _ _ _

theorem localPerm_away {f : X ↪ Z} {g : Y ↪ Z} (h : ∀ i j, f i ≠ g j)
    (p : Equiv.Perm (Config X)) (σ : Config Z) : localPerm f p σ ∘ g = σ ∘ g :=
  patch_away h _ _

theorem localPerm_comm {f : X ↪ Z} {g : Y ↪ Z} (h : ∀ i j, f i ≠ g j)
    (p : Equiv.Perm (Config X)) (q : Equiv.Perm (Config Y)) (σ : Config Z) :
    localPerm f p (localPerm g q σ) = localPerm g q (localPerm f p σ) := by
  change patch f (localPerm g q σ) (p (localPerm g q σ ∘ f)) =
    patch g (localPerm f p σ) (q (localPerm f p σ ∘ g))
  rw [localPerm_away h,localPerm_away (fun j i => Ne.symm (h i j))]
  exact patch_commute h _ _ _

def interchange (f : X ↪ Y) (a b : Config X) := localPerm f (Equiv.swap a b)

theorem interchange_of_eq (f : X ↪ Y) (a b : Config X) {σ} (h : σ ∘ f = a) :
    interchange f a b σ = patch f σ b := by
  simp [interchange,localPerm,h]

theorem interchange_fixed (f : X ↪ Y) (a b : Config X) {σ} (h : σ ∘ f ≠ a) (k : σ ∘ f ≠ b) :
    interchange f a b σ = σ := by
  simp [interchange,localPerm,Equiv.swap_apply_of_ne_of_ne h k]

theorem interchange_involutive (f : X ↪ Y) (a b : Config X) :
    Function.Involutive (interchange f a b) := by
  intro σ
  simp [interchange,localPerm]

theorem interchange_symm (f : X ↪ Y) (a b : Config X) :
    interchange f a b = interchange f b a := by rw [interchange,interchange,Equiv.swap_comm]

theorem bits_out_iff (f : X ↪ Y) (σ τ : Config Y) :
    (splitConfig f σ).1 = (splitConfig f τ).1 ↔
    ∀ i, i ∉ Set.range f → σ i = τ i :=
  ⟨fun he i hi => congrFun he ⟨i,hi⟩,fun he => funext fun i => he i i.property⟩

theorem patch_iff (f : X ↪ Y) (σ τ : Config Y) (b : Config X) :
    τ = patch f σ b ↔ τ ∘ f = b ∧ ∀ i, i ∉ Set.range f → σ i = τ i := by
  constructor
  · rintro rfl
    exact ⟨patch_comp _ _ _,fun _ hi => (patch_out _ _ hi).symm⟩
  rintro ⟨hu,he⟩
  funext i
  by_cases hi : i ∈ Set.range f
  · obtain ⟨j,rfl⟩ := hi
    rw [patch_in]
    exact congrFun hu j
  rw [patch_out _ _ hi,he _ hi]

end Patch

section Affinity

variable {X Y : Type} [Fintype X] [Fintype Y] {m : Table Y}

theorem Rep.pulled {n : Table Y} (h : Rep n) (f : X ↪ Y) : Rep (pull f n) :=
  h.restrict f

theorem Rep.embed {n : Table Y} (h : Rep n) (f : X ↪ Y) (A : Op X) :
    moment n (extendOp f A) = moment (pull f n) A := h.embedded _ _

theorem rep_root (p : Config X → ℝ) : Rep (rootState p) := rep_pure _

def embeddedUnit (f : X ↪ Y) (a b : Config X) := extendOp f (rowUnit a b)

theorem embedded_entry (f : X ↪ Y) (a b : Config X) (σ τ : Config Y) :
    embeddedUnit f a b σ τ =
    if σ ∘ f = a ∧ τ = patch f σ b then 1 else 0 := by
  simp only [embeddedUnit,extendOp,Matrix.of_apply,rowUnit_entry]
  simp only [bits_out_iff,patch_iff]
  split_ifs <;> tauto

theorem embedded_commutes (f : X ↪ Y) (a b : Config X) (σ τ : Config Y) :
    embeddedUnit f a b σ τ =
    if σ ∘ f = a ∧ τ = interchange f a b σ then 1 else 0 := by
  rw [embedded_entry]
  by_cases h : σ ∘ f = a
  · rw [interchange_of_eq _ _ _ h]
  · simp [h]

theorem panel_pull (h : Rep m) (f : X ↪ Y) (a b : Config X) :
    panel (pull f m) a b =
    ∑ σ, if σ ∘ f = a then panel m σ (patch f σ b) else 0 := by
  rw [panel_moment (h.pulled f),← h.embed,moment_panel]
  change (∑ σ, ∑ τ, embeddedUnit f a b σ τ * panel m σ τ) = _
  refine Finset.sum_congr rfl fun σ _ => ?_
  by_cases he : σ ∘ f = a <;> simp [embedded_entry,he,ite_mul]

theorem panel_pull_swap (h : Rep m) (f : X ↪ Y) (a b : Config X) :
    panel (pull f m) a b =
    ∑ σ, if σ ∘ f = a then panel m σ (interchange f a b σ) else 0 := by
  rw [panel_pull h]
  exact Finset.sum_congr rfl fun σ _ => by
    by_cases he : σ ∘ f = a
    · rw [interchange_of_eq _ _ _ he]
    · simp [he]

theorem law_pull (h : Rep m) (f : X ↪ Y) (a : Config X) :
    law (pull f m) a = ∑ σ, if σ ∘ f = a then law m σ else 0 := by
  rw [law,panel_pull h,Complex.re_sum]
  refine Finset.sum_congr rfl fun σ _ => ?_
  by_cases he : σ ∘ f = a
  · subst a; simp [law]
  · simp [he]

theorem panel_complete (h : Rep m) (f : X ↪ Y) (hf : Function.Surjective f) (a b : Config Y) :
    panel (pull f m) (a ∘ f) (b ∘ f) = panel m a b := by
  rw [panel_pull h]
  have he (σ : Config Y) : σ ∘ f = a ∘ f ↔ σ = a := (hf.injective_comp_right.eq_iff)
  have hb : patch f a (b ∘ f) = b := ((patch_iff _ _ _ _).mpr
    ⟨rfl,fun i hi => False.elim (hi (hf i))⟩).symm
  simp [he,hb]

def affinity (p : Config Y → ℝ) (f : X ↪ Y) (a b : Config X) :=
  ∑ σ, if σ ∘ f = a then Real.sqrt (p σ) * Real.sqrt (p (interchange f a b σ)) else 0

theorem affinity_nonneg (p : Config Y → ℝ) (f : X ↪ Y) (a b : Config X) : 0 ≤ affinity p f a b :=
  Finset.sum_nonneg fun _ _ => by split <;> positivity

theorem affinity_eq (p : Config Y → ℝ) (f : X ↪ Y) (a b : Config X) :
    panel (pull f (rootState p)) a b = (affinity p f a b : ℂ) := by
  rw [panel_pull_swap (rep_root _)]
  simp only [affinity,root_panel,Complex.ofReal_sum,apply_ite Complex.ofReal,Complex.ofReal_zero]

theorem panel_affinity (h : Rep m) (f : X ↪ Y) (a b : Config X) :
    ‖panel (pull f m) a b‖ ≤ affinity (law m) f a b := by
  rw [panel_pull_swap h]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun σ _ => ?_)
  split <;> first | exact panel_bound h _ _ | simp

theorem affinity_symm (p : Config Y → ℝ) (f : X ↪ Y) (a b : Config X) :
    affinity p f a b = affinity p f b a := by
  apply Complex.ofReal_injective
  rw [← affinity_eq,← affinity_eq]
  have he := panel_conj ((rep_root p).pulled f) a b
  rw [← he,affinity_eq,Complex.conj_ofReal]

end Affinity

section Domino


variable {X Y : Type}

def domino (a b : C) : Config Bool := fun t => if t then b else a

def pairEmb {x y : X} (h : x ≠ y) : Bool ↪ X :=
  ⟨fun t => if t then y else x, by
    intro i j he
    cases i <;> cases j <;> simp_all [Ne.symm h]⟩

@[simp] theorem pairEmb_false {x y : X} (h : x ≠ y) : pairEmb h false = x := rfl
@[simp] theorem pairEmb_true {x y : X} (h : x ≠ y) : pairEmb h true = y := rfl
@[simp] theorem domino_false (a b : C) : domino a b false = a := rfl
@[simp] theorem domino_true (a b : C) : domino a b true = b := rfl

theorem match_domino (σ : Config X) (f : Bool ↪ X) (a b : C) :
    σ ∘ f = domino a b ↔ σ (f false) = a ∧ σ (f true) = b := by
  simp [funext_iff,Bool.forall_bool]

theorem patch_domino [DecidableEq X] (σ : Config X) (f : Bool ↪ X) (a b : C) :
    patch f σ (domino a b) =
    Function.update (Function.update σ (f false) a) (f true) b := by
  funext i
  by_cases hi : i ∈ Set.range f
  · obtain ⟨j,rfl⟩ := hi
    cases j <;> simp
  have h₀ : i ≠ f false := fun he => hi ⟨_,he.symm⟩
  have h₁ : i ≠ f true := fun he => hi ⟨_,he.symm⟩
  rw [patch_out _ _ hi,Function.update_of_ne h₁,Function.update_of_ne h₀]

variable [Fintype X] [Fintype Y]

theorem embedded_action (f : X ↪ Y) (a b : Config X) (ψ : Wave Y) (σ : Config Y) :
    (embeddedUnit f a b *ᵥ ψ) σ = if σ ∘ f = a then ψ (patch f σ b) else 0 := by
  rw [Matrix.mulVec,dotProduct]
  by_cases he : σ ∘ f = a <;> simp [embedded_entry,he,ite_mul]

theorem edge_site (f : Bool ↪ X) (a b i j : C) :
    unitOp (f false) (a,i) * unitOp (f true) (b,j) =
      embeddedUnit f (domino a b) (domino i j) := by
  apply Matrix.ext_iff_mulVec.mpr
  intro ψ
  funext σ
  rw [← Matrix.mulVec_mulVec,unitOp_apply,unitOp_apply,embedded_action,
    patch_domino,Function.update_of_ne (f.injective.ne (by decide : true ≠ false))]
  simp only [match_domino,ite_and]

theorem site_pair (f : Bool ↪ X) (a b i j : C) {m : Table X} (h : Rep m) :
    m [(f false,a,i),(f true,b,j)] =
    panel (pull f m) (domino a b) (domino i j) := by
  rw [← moment_units h,edge_site,embeddedUnit,h.embed,← panel_moment (h.pulled _)]

end Domino

section Moves

abbrev Move := Bool × Ind

def headPair (u : Move) : Config Bool :=
  if u.1 then domino u.2.1 u.2.1 else domino u.2.1 u.2.2

def tailPair (u : Move) : Config Bool :=
  if u.1 then domino u.2.2 u.2.2 else domino u.2.2 u.2.1

def rate (J K : ℝ) (u : Move) : ℝ := if u.1 then K+J else -J

def Interior (J K : ℝ) := 0 < -J ∧ 0 < K+J

theorem Interior.rate_pos {J K : ℝ} (h : Interior J K) (u : Move) : 0 < rate J K u :=
  by unfold rate; split; exact h.2; exact h.1

theorem interior_of_ratio {J K : ℝ} (hK : 0 < K) (ha : -1 < J/K) (hb : J/K < 0) :
    Interior J K := by
  rw [lt_div_iff₀ hK] at ha
  rw [div_lt_iff₀ hK] at hb
  exact ⟨by linarith,by linarith⟩

variable {X : Type} [Fintype X]

def jump (m : Table X) (f : Bool ↪ X) (u : Move) : ℝ :=
  (panel (pull f m) (headPair u) (tailPair u)).re

theorem gain_jump (J K : ℝ) {m : Table X} (hm : Rep m) (f : Bool ↪ X) :
    gain J K m (f false) (f true) = K * (m []).re + ∑ u : Move, rate J K u * jump m f u := by
  simp only [gain, Fintype.sum_prod_type, Fintype.sum_bool,rate,jump,headPair,tailPair,
    ite_true,Bool.false_eq_true,ite_false,site_pair f _ _ _ _ hm,Finset.sum_add_distrib]
  rw [add_comm (∑ a : C, ∑ b : C, -J * _)]

theorem jump_root (p : Config X → ℝ) (f : Bool ↪ X) (u : Move) :
    jump (rootState p) f u = affinity p f (headPair u) (tailPair u) := by
  rw [jump,affinity_eq,Complex.ofReal_re]

theorem jump_dominate {n : Table X} (h : Rep n) (f : Bool ↪ X) (u : Move) :
    jump n f u ≤ jump (rootState (law n)) f u := by
  rw [jump_root]
  exact (Complex.re_le_norm _).trans (panel_affinity h _ _ _)

structure ProbLaw {X : Type} [Fintype X] (p : Config X → ℝ) : Prop where
  nonneg : ∀ σ, 0 ≤ p σ
  mass : ∑ σ, p σ = 1

theorem prob_law {n : Table X} (h : n ∈ ensembles X) : ProbLaw (law n) :=
  ⟨law_nonneg (ensemble_family h),law_sum h⟩

end Moves

end Nematic
