module

public import Nematic.Perron

/-!
# Local changes of the configuration law and phase estimates
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace Nematic

section Blend

variable {X Y : Type} {ε : ℝ}

def exchange (f : Bool ↪ X) (u : Move) : Equiv.Perm (Config X) :=
  interchange f (headPair u) (tailPair u)

def blend (ε : ℝ) (p : Config X → ℝ) (f : Bool ↪ X) (u : Move) : Config X → ℝ :=
  fun σ => (1-ε) * p σ + ε * p (exchange f u σ)

def Apart (f g : Bool ↪ X) := ∀ i j, f i ≠ g j

theorem Apart.symm {f g : Bool ↪ X} (h : Apart f g) : Apart g f :=
  fun i j => (h j i).symm

theorem exchange_twice (f : Bool ↪ X) (u : Move) : Function.Involutive (exchange f u) :=
  interchange_involutive _ _ _

theorem Apart.swap {f g : Bool ↪ X} (h : Apart f g) (u v : Move) (σ) :
    exchange f u (exchange g v σ) = exchange g v (exchange f u σ) :=
  localPerm_comm h _ _ _

theorem Apart.restrict {f g : Bool ↪ X} (h : Apart f g) (u : Move) (σ) :
    exchange f u σ ∘ g = σ ∘ g := localPerm_away h _ _

theorem Apart.blend {f g : Bool ↪ X} (h : Apart f g) (ε : ℝ) (p : Config X → ℝ) (u v : Move) :
    Nematic.blend ε (Nematic.blend ε p f u) g v = Nematic.blend ε (Nematic.blend ε p g v) f u := by
  funext σ
  simp only [Nematic.blend,h.swap u v]
  ring

theorem patch_trans (f : Bool ↪ X) (g : X ↪ Y) (σ : Config Y) (a : Config Bool) :
    patch (f.trans g) σ a ∘ g = patch f (σ ∘ g) a := by
  funext i
  by_cases hi : i ∈ Set.range f
  · obtain ⟨j,rfl⟩ := hi
    change patch (f.trans g) σ a ((f.trans g) j) = _
    rw [patch_in,patch_in]
  have he : g i ∉ Set.range (f.trans g) := by
    rintro ⟨j,hj⟩
    exact hi ⟨j,g.injective hj⟩
  rw [Function.comp_apply,patch_out _ _ he,patch_out _ _ hi]
  rfl

theorem exchange_trans (f : Bool ↪ X) (g : X ↪ Y) (σ : Config Y) (u : Move) :
    exchange (f.trans g) u σ ∘ g = exchange f u (σ ∘ g) :=
  patch_trans f g σ _

variable [Fintype X] {p : Config X → ℝ}

theorem ProbLaw.blend (hp : ProbLaw p) (hε : ε ∈ Set.Icc (0:ℝ) 1) (f : Bool ↪ X) (u : Move) :
    ProbLaw (Nematic.blend ε p f u) := by
  constructor
  · intro σ
    exact add_nonneg (mul_nonneg (sub_nonneg.mpr hε.2) (hp.nonneg _)) (mul_nonneg hε.1 (hp.nonneg _))
  · simp only [Nematic.blend,Finset.sum_add_distrib,← Finset.mul_sum,Equiv.sum_comp (exchange f u),
      hp.mass]
    ring

end Blend

section Concavity

open Real

variable {X : Type} [Fintype X] {p : Config X → ℝ} {f g : Bool ↪ X} {ε : ℝ}

theorem sqrt_mix {a b c d : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (hd : 0 ≤ d)
    (h : ε ∈ Set.Icc (0:ℝ) 1) :
    (1-ε)*(√a*√b) + ε*(√c*√d) ≤ √((1-ε)*a+ε*c) * √((1-ε)*b+ε*d) := by
  have h₁ := sub_nonneg.mpr h.2
  have h₂ := h.1
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow,sq_sqrt (by positivity),sq_sqrt (by positivity)]
  have hs := mul_nonneg (mul_nonneg h₁ h₂) (sq_nonneg (√a*√d-√b*√c))
  rw [sub_sq,mul_pow,mul_pow,sq_sqrt ha,sq_sqrt hb,sq_sqrt hc,sq_sqrt hd] at hs
  rw [add_sq,mul_pow,mul_pow,mul_pow,mul_pow,sq_sqrt ha,sq_sqrt hb,sq_sqrt hc,sq_sqrt hd]
  linarith only [hs]

theorem blend_affinity (hp : ProbLaw p) (h : ε ∈ Set.Icc (0:ℝ) 1) (f g : Bool ↪ X)
    (u : Move) (a b : Config Bool) :
    (1-ε)*affinity p g a b + ε*affinity (p ∘ exchange f u) g a b ≤
    affinity (blend ε p f u) g a b := by
  unfold affinity
  rw [Finset.mul_sum,Finset.mul_sum,← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro σ _
  split
  · exact sqrt_mix (hp.nonneg _) (hp.nonneg _) (hp.nonneg _) (hp.nonneg _) h
  · simp

theorem Apart.affinity (hd : Apart f g) (p : Config X → ℝ) (u : Move) (a b : Config Bool) :
    Nematic.affinity (p ∘ exchange f u) g a b = Nematic.affinity p g a b := by
  unfold Nematic.affinity
  refine Fintype.sum_equiv (exchange f u) _ _ fun σ => ?_
  have hs : exchange f u (interchange g a b σ) = interchange g a b (exchange f u σ) :=
    localPerm_comm hd _ _ _
  simp only [Function.comp_apply,hs,hd.restrict u]

theorem Apart.mono (hd : Apart f g) (hp : ProbLaw p) (h : ε ∈ Set.Icc (0:ℝ) 1)
    (u v : Move) :
    jump (rootState p) g v ≤ jump (rootState (Nematic.blend ε p f u)) g v := by
  rw [jump_root,jump_root]
  have he := blend_affinity hp h f g u (headPair v) (tailPair v)
  rw [hd.affinity] at he
  linarith

theorem jump_root_le_one (hp : ProbLaw p) (g : Bool ↪ X) (v : Move) :
    jump (rootState p) g v ≤ 1 :=
  (Complex.re_le_norm _).trans (ensemble_bound
    ((rep_root p).pulled g |>.normal (show rootState p [] = 1 from ensemble_empty (root_ensemble hp.nonneg hp.mass))) _)

theorem blend_loss (hp : ProbLaw p) (h : ε ∈ Set.Icc (0:ℝ) 1)
    (f g : Bool ↪ X) (u v : Move) :
    jump (rootState p) g v - ε ≤ jump (rootState (blend ε p f u)) g v := by
  have he := blend_affinity hp h f g u (headPair v) (tailPair v)
  have hl := mul_le_mul_of_nonneg_left (jump_root_le_one hp g v) h.1
  rw [jump_root] at hl
  rw [jump_root,jump_root]
  linarith only [hl,he,mul_nonneg h.1
    (affinity_nonneg (p ∘ exchange f u) g (headPair v) (tailPair v))]

end Concavity

def profit (ε : ℝ) {X : Type} [Fintype X] (p : Config X → ℝ) (f : Bool ↪ X) (u : Move) :=
  jump (rootState (blend ε p f u)) f u - jump (rootState p) f u

section Weight

open Real

variable {X Y : Type} [Fintype X] {p : Config X → ℝ} {m : Table X}

def affinityAt (p : Config X → ℝ) (σ τ : Config X) := √(p σ) * √(p τ)

def travel (p : Config X → ℝ) (T : Equiv.Perm (Config X)) (σ : Config X) :=
  affinityAt p σ (T σ)

def pick (f : Y ↪ X) (a : Config Y) (v : Config X → ℝ) :=
  ∑ σ, if σ ∘ f = a then v σ else 0

theorem pick_sub (f : Y ↪ X) (a : Config Y) (v w : Config X → ℝ) :
    pick f a (fun σ => v σ - w σ) = pick f a v - pick f a w := by
  rw [pick,pick,pick,← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun σ _ => by split <;> simp

theorem pick_interchange (f : Y ↪ X) (a b : Config Y) (v : Config X → ℝ) :
    pick f b v = pick f a (fun σ => v (interchange f a b σ)) := by
  unfold pick
  symm
  refine Fintype.sum_equiv (interchange f a b) _ _ fun σ => ?_
  have he : interchange f a b σ ∘ f = b ↔ σ ∘ f = a := by
    rw [interchange,localPerm_comp]
    rw [← Equiv.eq_symm_apply]
    simp
  simp only [he]

theorem pick_twice (f : Y ↪ X) {a b : Config Y} (hab : a ≠ b) (v : Config X → ℝ)
    (hs : ∀ σ, v (interchange f a b σ) = v σ)
    (hz : ∀ σ, σ ∘ f ≠ a → σ ∘ f ≠ b → v σ = 0) :
    ∑ σ, v σ = 2 * pick f a v := by
  rw [two_mul]
  have he : pick f b v = pick f a v := by rw [pick_interchange f a b v]; simp only [hs]
  conv => rhs; rhs; rw [← he]
  rw [pick,pick,← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro σ _
  by_cases ha : σ ∘ f = a
  · simp [ha,hab]
  by_cases hb : σ ∘ f = b
  · simp [hb,hab.symm]
  simp [ha,hb,hz σ ha hb]

theorem pick_panel (h : Rep m) (f : Y ↪ X) [Fintype Y] (a b : Config Y) :
    pick f a (fun σ => (panel m σ (interchange f a b σ)).re) =
      (panel (pull f m) a b).re := by
  rw [panel_pull_swap h,Complex.re_sum,pick]
  exact Finset.sum_congr rfl fun _ _ => by split <;> simp

theorem pick_travel [Fintype Y] (p : Config X → ℝ) (f : Y ↪ X) (a b : Config Y) :
    pick f a (travel p (interchange f a b)) = affinity p f a b := by
  unfold pick affinity
  apply Finset.sum_congr rfl
  intro σ _
  by_cases ha : σ ∘ f = a
  · simp only [ha,ite_true]; rfl
  · simp only [ha,ite_false]

omit [Fintype X] in
theorem travel_nonneg (p : Config X → ℝ) (T : Equiv.Perm (Config X)) (σ) :
    0 ≤ travel p T σ := mul_nonneg (sqrt_nonneg _) (sqrt_nonneg _)

omit [Fintype X] in
theorem travel_symm (p : Config X → ℝ) {T : Equiv.Perm (Config X)} (h : Function.Involutive T) (σ) :
    travel p T (T σ) = travel p T σ := by simp [travel,affinityAt,h σ,mul_comm]

theorem affinityAt_le (hp : ProbLaw p) (σ τ) :
    affinityAt p σ τ ≤ (p σ + p τ)/2 := by
  unfold affinityAt
  nlinarith only [sq_nonneg (√(p σ)-√(p τ)),sq_sqrt (hp.nonneg σ),sq_sqrt (hp.nonneg τ)]

theorem travel_sum_le (hp : ProbLaw p) (T : Equiv.Perm (Config X)) : ∑ σ, travel p T σ ≤ 1 := by
  refine (Finset.sum_le_sum (s := Finset.univ) (fun σ _ => affinityAt_le hp σ (T σ))).trans ?_
  rw [← Finset.sum_div,Finset.sum_add_distrib,Equiv.sum_comp T,hp.mass]
  norm_num

theorem travel_change (p : Config X → ℝ) (ε : ℝ) (f : Bool ↪ X) (u : Move) (hd : headPair u ≠ tailPair u) :
    ∑ σ, (travel (blend ε p f u) (exchange f u) σ - travel p (exchange f u) σ) =
      2 * profit ε p f u := by
  rw [pick_twice f hd _ (fun σ => by
    simp only [exchange,travel_symm _ (interchange_involutive f (headPair u) (tailPair u))]) (fun σ ha hb => by
      have he : exchange f u σ = σ := interchange_fixed _ _ _ ha hb
      have hp : blend ε p f u σ = p σ := by unfold blend; rw [he]; ring
      simp only [travel,he,affinityAt,hp,sub_self]),pick_sub]
  simp only [exchange,pick_travel,profit,jump_root]

theorem travel_defect (hm : Rep m) (f : Bool ↪ X) (u : Move) (hd : headPair u ≠ tailPair u) :
    ∑ σ, (travel (law m) (exchange f u) σ - (panel m σ (exchange f u σ)).re) =
      2 * (jump (rootState (law m)) f u - jump m f u) := by
  rw [pick_twice f hd _ (fun σ => by
    change travel _ (exchange f u) (exchange f u σ) - (panel m (exchange f u σ)
      (exchange f u (exchange f u σ))).re = _
    rw [travel_symm _ (exchange_twice f u),exchange_twice f u σ,← panel_conj hm]
    rfl) (fun σ ha hb => by
      have he : exchange f u σ = σ := interchange_fixed _ _ _ ha hb
      simp only [travel,he,affinityAt,mul_self_sqrt (law_nonneg hm _)]
      exact sub_self _),pick_sub]
  rw [jump_root]
  simp only [exchange,pick_travel,pick_panel hm,jump]

end Weight

section Comparison

open Real

variable {X : Type} [Fintype X] {p : Config X → ℝ} {ε δ : ℝ}

def mean (p k : Config X → ℝ) := ∑ σ, p σ * k σ

def Test (k : Config X → ℝ) := ∀ σ, k σ ∈ Set.Icc (0:ℝ) 2

theorem mean_nonneg {k : Config X → ℝ} (hp : ∀ σ, 0 ≤ p σ) (hk : Test k) : 0 ≤ mean p k :=
  Finset.sum_nonneg fun σ _ => mul_nonneg (hp σ) (hk σ).1

theorem surplus (hp : ProbLaw p) (hε : ε ∈ Set.Icc (0:ℝ) 1) (f : Bool ↪ X) (u : Move) (σ) :
    (1-ε) * travel p (exchange f u) σ ≤ travel (blend ε p f u) (exchange f u) σ := by
  refine le_trans (le_add_of_nonneg_right (mul_nonneg hε.1
    (travel_nonneg (p ∘ exchange f u) (exchange f u) σ))) ?_
  exact sqrt_mix (hp.nonneg _) (hp.nonneg _) (hp.nonneg _) (hp.nonneg _) hε

theorem cross_lower (hp : ProbLaw p) (hδ : δ ∈ Set.Icc (0:ℝ) (1/2))
    (f : Bool ↪ X) (u : Move) (σ) :
    δ / 2 * p σ ≤ travel (blend (δ^2) p f u) (exchange f u) σ := by
  have h := hp.nonneg σ
  have hg := hp.nonneg (exchange f u σ)
  have he : δ^2 ∈ Set.Icc (0:ℝ) 1 := ⟨sq_nonneg _,by nlinarith [hδ.1,hδ.2]⟩
  have hq := hp.blend he f u
  unfold travel affinityAt
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow,mul_pow,sq_sqrt (hq.nonneg _),sq_sqrt (hq.nonneg _)]
  have h₁ : (1/4:ℝ)*p σ ≤ blend (δ^2) p f u σ := by
    refine le_trans (mul_le_mul_of_nonneg_right ?_ h) (le_add_of_nonneg_right
      (mul_nonneg (sq_nonneg δ) hg))
    nlinarith [hδ.1,hδ.2]
  have h₂ : δ^2 * p σ ≤ blend (δ^2) p f u (exchange f u σ) := by
    rw [blend,exchange_twice f u σ]
    exact le_add_of_nonneg_left (mul_nonneg (sub_nonneg.mpr he.2) hg)
  convert mul_le_mul h₁ h₂ (by positivity) (hq.nonneg _) using 1
  ring

theorem compare_mean (hp : ProbLaw p) (hδ : δ ∈ Set.Icc (0:ℝ) (1/2))
    (f : Bool ↪ X) (u : Move) (hd : headPair u ≠ tailPair u) {k} (hk : Test k) :
    δ / 2 * mean p k ≤ mean (travel p (exchange f u)) k +
      2 * (2 * profit (δ^2) p f u + δ^2) := by
  have he : δ^2 ∈ Set.Icc (0:ℝ) 1 := ⟨sq_nonneg _,by nlinarith [hδ.1,hδ.2]⟩
  let w := travel p (exchange f u)
  let v := travel (blend (δ^2) p f u) (exchange f u)
  have hs (σ) : δ / 2 * (p σ*k σ) ≤ w σ*k σ + 2*((v σ-w σ) + δ^2*w σ) := by
    have hb : (1-δ^2)* w σ ≤ v σ := surplus hp he f u σ
    have hl : δ / 2 * p σ ≤ v σ := cross_lower hp hδ f u σ
    have ht : 0 ≤ w σ := travel_nonneg _ _ _
    linarith only [mul_le_mul_of_nonneg_right hl (hk σ).1,
      mul_nonneg (sub_nonneg.mpr hb) (sub_nonneg.mpr (hk σ).2),
      mul_nonneg (mul_nonneg (sq_nonneg δ) ht) (hk σ).1]
  have hh := Finset.sum_le_sum (s := Finset.univ) fun σ _ => hs σ
  simp only [← Finset.mul_sum,Finset.sum_add_distrib] at hh
  refine hh.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left (add_le_add ?_ ?_) (by norm_num)))
  · exact le_of_eq (travel_change p (δ^2) f u hd)
  · exact mul_le_of_le_one_right (sq_nonneg _) (travel_sum_le hp _)

end Comparison

section Angle

open Real

variable {X : Type} [Fintype X] {m : Table X}

def cosine (m : Table X) (σ τ : Config X) :=
  (panel m σ τ).re / affinityAt (law m) σ τ

def deviation (m : Table X) (σ τ : Config X) := 1 - cosine m σ τ

theorem cosine_bound (h : Rep m) (σ τ) : |cosine m σ τ| ≤ 1 := by
  have he : |(panel m σ τ).re| ≤ affinityAt (law m) σ τ :=
    (Complex.abs_re_le_norm _).trans (panel_bound h _ _)
  rw [cosine,abs_div]
  exact div_le_one_of_le₀ (he.trans (le_abs_self _)) (abs_nonneg _)

theorem deviation_test (h : Rep m) (T : Equiv.Perm (Config X)) :
    Test (fun σ => deviation m σ (T σ)) := by
  intro σ
  have hb := abs_le.mp (cosine_bound h σ (T σ))
  exact ⟨sub_nonneg.mpr hb.2,by unfold deviation; linarith [hb.1]⟩

theorem deviation_product (h : Rep m) (σ τ) :
    affinityAt (law m) σ τ * deviation m σ τ =
      affinityAt (law m) σ τ - (panel m σ τ).re := by
  rw [deviation,cosine,mul_sub,mul_one]
  by_cases he : affinityAt (law m) σ τ = 0
  · have hz := norm_le_zero_iff.mp ((panel_bound h σ τ).trans_eq he)
    simp [hz]
  rw [mul_div_cancel₀ _ he]

def projDot (a b : ℂ) (s t : ℝ) := a.re / s * (b.re / t) + a.im / s * (b.im / t)

theorem projDot_eq (a b : ℂ) (s t : ℝ) : projDot a b s t = (conj a * b).re / (s*t) := by
  simp only [projDot,Complex.mul_re,Complex.conj_re,Complex.conj_im,div_eq_mul_inv,mul_inv_rev]
  ring

theorem projDot_bound (a b c : ℂ) (s t u : ℝ) :
    4 * projDot a b s t + 4 * projDot b c t u - 2 * projDot a c s u ≤
      projDot a a s s + 4 * projDot b b t t + projDot c c u u := by
  unfold projDot
  nlinarith only [sq_nonneg (a.re/s - 2*(b.re/t) + c.re/u),
    sq_nonneg (a.im/s - 2*(b.im/t) + c.im/u)]

theorem cosine_formula {ι : Type} [Fintype ι] (ψ : ι → Wave X) (σ τ) :
    cosine (family ψ) σ τ = ∑ i, projDot (ψ i σ) (ψ i τ)
      (√(law (family ψ) σ)) (√(law (family ψ) τ)) := by
  rw [cosine,panel_family,Complex.re_sum,Finset.sum_div]
  simp only [projDot_eq,affinityAt]

theorem deviation_triangle (h : Rep m) (σ τ υ : Config X) :
    deviation m σ υ ≤ 2 * (deviation m σ τ + deviation m τ υ) := by
  have he : 4*cosine m σ τ + 4*cosine m τ υ - 2*cosine m σ υ ≤
      cosine m σ σ + 4*cosine m τ τ + cosine m υ υ := by
    obtain ⟨ψ,rfl⟩ := h
    simp only [cosine_formula,Finset.mul_sum,← Finset.sum_add_distrib,← Finset.sum_sub_distrib]
    exact Finset.sum_le_sum fun _ _ => projDot_bound _ _ _ _ _ _
  unfold deviation
  linarith only [he,(abs_le.mp (cosine_bound h σ σ)).2,
    (abs_le.mp (cosine_bound h τ τ)).2,(abs_le.mp (cosine_bound h υ υ)).2]

theorem deviation_weighted (h : Rep m) (f : Bool ↪ X) (u : Move) (hd : headPair u ≠ tailPair u) :
    mean (travel (law m) (exchange f u)) (fun σ => deviation m σ (exchange f u σ)) =
    2 * (jump (rootState (law m)) f u - jump m f u) := by
  rw [← travel_defect h _ _ hd]
  exact Finset.sum_congr rfl fun _ _ => deviation_product h _ _

end Angle

section Estimates
open Real
variable {X : Type} [Fintype X] {p k : Config X → ℝ}
theorem mean_cs (hp : ProbLaw p) (hk : Test k) (Q : Equiv.Perm (Config X)) :
    mean (travel p Q) k ≤ √(mean p k) * √2 := by
  let f (σ) := p σ * k σ
  let g (σ) := p (Q σ) * k σ
  have hf (σ) : 0 ≤ f σ := mul_nonneg (hp.nonneg _) (hk _).1
  have hg (σ) : 0 ≤ g σ := mul_nonneg (hp.nonneg _) (hk _).1
  have hs : ∑ σ, g σ ≤ 2 := by
    refine (Finset.sum_le_sum (s := Finset.univ) fun σ _ =>
      mul_le_mul_of_nonneg_left (hk σ).2 (hp.nonneg (Q σ))).trans ?_
    rw [← Finset.sum_mul,Equiv.sum_comp Q,hp.mass,one_mul]
  refine le_trans ?_ ((sum_sqrt_mul_sqrt_le Finset.univ hf hg).trans
    (mul_le_mul_of_nonneg_left (sqrt_le_sqrt hs) (sqrt_nonneg _)))
  refine le_of_eq (Finset.sum_congr rfl fun σ _ => ?_)
  unfold f g travel affinityAt
  rw [sqrt_mul (hp.nonneg _),sqrt_mul (hp.nonneg _),mul_mul_mul_comm,mul_self_sqrt (hk σ).1]

theorem travel_pull (p k : Config X → ℝ) (Q : Equiv.Perm (Config X)) (hq : Function.Involutive Q) :
    mean (travel p Q) k = mean (travel p Q) (k ∘ Q) := by
  unfold mean
  symm
  refine Fintype.sum_equiv Q _ _ fun σ => ?_
  rw [travel_symm _ hq]
  rfl

end Estimates
end Nematic
