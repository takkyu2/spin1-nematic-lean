module

public import Nematic.Kernel

/-!
# Square means attain the infimum over all windows
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace Nematic

section Sampling

variable {E : Type} [AddCommGroup E] [Module ℝ E]

def block (L : ℕ) (f : Site L → E) : E := ∑ i, (volume L)⁻¹ • f i

def sample (L : ℕ) (f : Cell → E) : E :=
  block L fun i => block L fun j => f (liftSite L j - liftSite L i)

theorem block_const (L : ℕ) (c : E) : block L (fun _ => c) = c := by
  rw [block,← Finset.sum_smul,sum_weight,one_smul]

theorem sample_const (L : ℕ) (c : E) : sample L (fun _ => c) = c := by
  simp only [sample, block_const]

theorem block_mem {s : Set E} (hs : Convex ℝ s) (L : ℕ) (f : Site L → E)
    (hf : ∀ i, f i ∈ s) : block L f ∈ s :=
  hs.sum_mem (fun _ _ => inv_nonneg.mpr (volume_pos L).le) (sum_weight L) (fun i _ => hf i)

theorem sample_mem {s : Set E} (hs : Convex ℝ s) (L : ℕ) (f : Cell → E)
    (hf : ∀ i, f i ∈ s) : sample L f ∈ s :=
  block_mem hs L _ fun _ => block_mem hs L _ fun _ => hf _

theorem sample_add (L : ℕ) (f g : Cell → E) :
    sample L (fun x => f x + g x) = sample L f + sample L g := by
  simp only [sample, block,smul_add,Finset.sum_add_distrib]

theorem sample_sub (L : ℕ) (f g : Cell → E) :
    sample L (fun x => f x - g x) = sample L f - sample L g := by
  simp only [sample, block,smul_sub,Finset.sum_sub_distrib]

theorem block_le (L : ℕ) {f g : Site L → ℝ} (h : ∀ i, f i ≤ g i) : block L f ≤ block L g :=
  Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (h i) (inv_nonneg.mpr (volume_pos _).le)

theorem sample_le (L : ℕ) {f g : Cell → ℝ} (h : ∀ x, f x ≤ g x) : sample L f ≤ sample L g :=
  block_le L fun _ => block_le L fun _ => h _

theorem norm_block (L : ℕ) (f : Site L → ℝ) :
    ‖block L f‖ ≤ block L (fun i => ‖f i‖) := by
  apply (norm_sum_le _ _).trans
  refine Finset.sum_le_sum fun i _ => ?_
  rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr (volume_pos L)),smul_eq_mul]

theorem block_formula (L : ℕ) (f : Site L → ℝ) : block L f = (∑ i, f i) / volume L := by
  simp [block,← Finset.mul_sum,div_eq_inv_mul]

theorem sample_shift_step (f : Cell → ℝ) {c : ℝ} (h : ∀ x, ‖f x‖ ≤ c) (a : Bool) :
    Tendsto (fun L => sample L (fun x => f (x + step a)) - sample L f) atTop (𝓝 0) := by
  apply squeeze_zero_norm (a := fun L : ℕ => (c+c) / (L + 3 : ℝ)) _
    (tendsto_const_nhds.div_atTop (tendsto_atTop_add_const_right _ 3 tendsto_natCast_atTop_atTop))
  intro L
  let u := project L (step a)
  have hp (i : Site L) : block L (fun j => f (liftSite L (j+u) - liftSite L i)) =
      block L (fun j => f (liftSite L j - liftSite L i)) :=
    Equiv.sum_comp (Equiv.addRight u) (fun j => (volume L)⁻¹ • f (liftSite L j - liftSite L i))
  unfold sample
  conv_lhs => enter [1,2]; simp only [← hp]
  simp only [block,← Finset.sum_sub_distrib,← smul_sub]
  refine (norm_block L _).trans ?_
  conv_rhs => rw [← block_const L ((c+c) / (L + 3 : ℝ))]
  refine block_le L fun i => (norm_block L _).trans ?_
  rw [block_formula,volume_eq,div_le_div_iff₀ (by positivity) (by positivity)]
  have he (j : Site L) :
      ‖f (liftSite L j - liftSite L i + step a) - f (liftSite L (j+u) - liftSite L i)‖ ≤
      if seam L j a then c+c else 0 := by
    split
    · exact (norm_sub_le _ _).trans (add_le_add (h _) (h _))
    · rename_i hn
      rw [show liftSite L (j + u) = _ from off_seam j a hn, sub_add_eq_add_sub, sub_self,norm_zero]
  have ht := Finset.sum_le_sum (s := Finset.univ) fun j _ => he j
  rw [seam_sum] at ht
  nlinarith [mul_le_mul_of_nonneg_right ht (show 0 ≤ (L + 3 : ℝ) by positivity)]

theorem int_slide {A : Type} (f : ℤ → A) (h : ∀ n, f (n+1) = f n) (k : ℤ) : f k = f 0 := by
  induction k using Int.induction_on with
  | zero => rfl
  | succ n ih => exact (h _).trans ih
  | pred n ih =>
    rw [← h, sub_add_cancel]
    exact ih

theorem constant_of_steps {A : Type} (f : Cell → A) (h : ∀ a x, f (x + step a) = f x)
    (x : Cell) : f x = f 0 := by
  obtain ⟨x,y⟩ := x
  have hx (i) : f (i+1,y) = f (i,y) := by simpa [step] using h false (i,y)
  have hy (i) : f (0,i+1) = f (0,i) := by simpa [step] using h true (0,i)
  exact (int_slide (fun i => f (i,y)) hx x).trans (int_slide (fun j => f (0,j)) hy y)


theorem sample_shift (f : Cell → ℝ) {c : ℝ} (h : ∀ x, ‖f x‖ ≤ c) (v : Cell) :
    Tendsto (fun L => sample L (fun x => f (x + v)) - sample L f) atTop (𝓝 0) := by
  let P (z : Cell) := Tendsto (fun L => sample L (fun x => f (x + z)) - sample L f)
    atTop (𝓝 0)
  have he (a : Bool) (z : Cell) : P (z + step a) ↔ P z := by
    have hb := sample_shift_step (fun x => f (x+z)) (fun x => h (x+z)) a
    simp only [add_right_comm _ (step a) z, add_assoc] at hb
    constructor
    · intro hz
      simpa only [sub_sub_sub_cancel_left,sub_zero,sub_self] using hz.sub hb
    · intro hz
      simpa only [sub_add_sub_cancel,add_zero] using hb.add hz
  rw [show Tendsto _ _ _ = P v from rfl,constant_of_steps P (fun a z => propext (he a z)) v]
  simp [P]

end Sampling

section Bragg

variable {ω : State} {I : Type} [Fintype I]

theorem avg_square (h : TI ω) (L : ℕ) :
    window ω (square L) = sample L (tensor ω 0) := by
  rw [square_map,window_map]
  have he (i j : Site L) := h.tensor_diff (liftSite L i) (liftSite L j)
  simp only [avgPair, sample, block_formula, he, ← Finset.sum_div, div_div, volume]

theorem avg_mixed (h : TI ω) (L : ℕ) (f : I → Cell) :
    block L (fun z => avgPair ω (liftSite L) (fun i => liftSite L z + f i)) =
    (∑ i, sample L (fun x => tensor ω 0 (x+f i))) / Fintype.card I := by
  have he (x z : Site L) (i : I) :
      tensor ω (liftSite L x) (liftSite L z + f i) =
      tensor ω 0 (liftSite L z - liftSite L x + f i) := by
    rw [h.tensor_diff,sub_add_eq_add_sub]
  simp only [block_formula,avgPair,he,sample,← Finset.sum_div,div_div,volume]
  rw [Finset.sum_comm]
  simp_rw [Finset.sum_comm (s := Finset.univ (α := Site L)) (t := Finset.univ (α := I))]
  ring

theorem avg_mixed_limit (h : TI ω) [Nonempty I] (f : I → Cell) :
    Tendsto (fun L => block L (fun z => avgPair ω (liftSite L) (fun i => liftSite L z + f i))
      - window ω (square L)) atTop (𝓝 0) := by
  have ht := (tendsto_finsetSum (Finset.univ : Finset I) (fun i _ =>
    sample_shift (tensor ω 0) (fun x => by rw [Real.norm_eq_abs]; exact tensor_bound h.1 _ _) (f i))
    ).div_const (Fintype.card I : ℝ)
  have hc : (Fintype.card I : ℝ) ≠ 0 := by exact_mod_cast (Fintype.card_ne_zero (α := I))
  simp only [Finset.sum_sub_distrib,Finset.sum_const,Finset.card_univ,nsmul_eq_mul,
    sub_div,mul_div_cancel_left₀ _ hc] at ht
  simp only [avg_mixed h,avg_square h]
  exact ht

theorem avg_polar (h : TI ω) (L : ℕ) (f : I → Cell) :
    2 * block L (fun z => avgPair ω (liftSite L) (fun i => liftSite L z + f i))
      ≤ window ω (square L) + avgPair ω f f := by
  have hp (z : Site L) := avgPair_polar h.1 (liftSite L) (fun i => liftSite L z + f i)
  have he (z : Site L) :
      avgPair ω (fun i => liftSite L z + f i) (fun i => liftSite L z + f i) = avgPair ω f f := by
    simp only [avgPair,h.tensor_shift]
  rw [square_map,window_map,← block_const L (avgPair ω (liftSite L) (liftSite L) + avgPair ω f f)]
  have hb : ∀ g : Site L → ℝ, 2 * block L g = block L (fun z => 2 * g z) := by
    intro g
    rw [block_formula,block_formula,← Finset.mul_sum,mul_div_assoc]
  rw [hb]
  exact block_le L fun z => (hp z).trans_eq (by rw [he])

theorem bragg_limit (h : TI ω) :
    Tendsto (fun L => window ω (square L)) atTop (𝓝 (bragg ω)) := by
  refine tendsto_order.mpr ⟨fun b hb => Eventually.of_forall fun L =>
    hb.trans_le (bragg_le h.1 (square_nonempty L)),?_⟩
  intro b hb
  obtain ⟨a,⟨F,hF,rfl⟩,ha⟩ := exists_lt_of_csInf_lt
    (s := {r | ∃ F : Finset Cell, F.Nonempty ∧ r = window ω F})
    ⟨_,square 0,square_nonempty 0,rfl⟩ hb
  let := hF.to_subtype
  rw [window_eq] at ha
  have ht := avg_mixed_limit h (inPatch F)
  filter_upwards [ht.eventually (lt_mem_nhds
    (show (avgPair ω (inPatch F) (inPatch F)-b)/2 < 0 by linarith))] with L hL
  linarith only [avg_polar h L (inPatch F), hL]

end Bragg
end Nematic
