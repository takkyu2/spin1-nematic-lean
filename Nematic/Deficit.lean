module

public import Nematic.Penalty
public import Nematic.Thermodynamics

/-!
# The torus deficit per packed cell and finite penalty inequalities
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace Nematic


variable {J K k δ : ℝ} {ω : State} {r n L : ℕ} {w : Word Cell} {F : Finset Cell}

def restrictBox (L : ℕ) (ω : State) : Table (Site L) := fun w => ω (relabel (liftSite L) w)

def deficit (J K : ℝ) (L : ℕ) (ω : State) :=
  boxPressure J K L * volume L * (ω []).re - score J K (torus L).edges (restrictBox L ω)

theorem box_value {g : Table (Site L)} (hg : Ground J K (torus L).edges g) :
    boxPressure J K L * volume L = score J K (torus L).edges g := by
  rw [hg.price,div_mul_cancel₀ _ (volume_pos L).ne']

theorem deficit_nn (J K : ℝ) (L : ℕ) (h : Local ω) : 0 ≤ deficit J K L ω := by
  obtain ⟨g,_,hg⟩ := exists_ground J K (torus L).edges
  rw [deficit,box_value hg,h.unit,Complex.one_re,mul_one]
  exact sub_nonneg.mpr (hg.2 _ (h _ _))

theorem Minimizes.deficit_zero (h : Minimizes J K ω) :
    Tendsto (fun L => deficit J K L ω / volume L) atTop (𝓝 0) := by
  have ht := ((box_pressure_limit J K).sub_const (Nematic.pressure J K)).add (boundary_zero J K)
  rw [sub_self,add_zero] at ht
  apply squeeze_zero (fun L => div_nonneg (deficit_nn J K L h.1.1) (volume_pos L).le) _ ht
  intro L
  rw [div_le_iff₀ (volume_pos L),deficit,h.1.1.unit,Complex.one_re,mul_one]
  have he := seam_total J K L h.1
  rw [h.pressure] at he
  have hb : (4 * bondBound J K / (L + 3 : ℝ)) * volume L = 4 * bondBound J K * (L + 3 : ℝ) := by
    rw [volume_eq]
    have : (0 : ℝ) < L + 3 := by positivity
    field_simp
  unfold restrictBox
  linarith only [he,hb]

theorem Minimizes.packed_zero (h : Minimizes J K ω) (r : ℕ) :
    Tendsto (fun n => deficit J K (packedL r n) ω / volume n) atTop (𝓝 0) := by
  have ht := (h.deficit_zero.comp (packedL_limit r)).mul_const ((stride r : ℝ)^2)
  rw [zero_mul] at ht
  apply ht.congr
  intro n
  rw [Function.comp_apply,packed_volume]
  have hp : 0 < (stride r : ℝ) := by unfold stride; positivity
  field_simp

theorem Minimizes.each (h : Minimizes J K ω) (r : ℕ) {b : ℝ}
    (hb : ∀ n, 0 ≤ deficit J K (packedL r n) ω + volume n * b) : 0 ≤ b := by
  have hh := ge_of_tendsto ((h.packed_zero r).add_const b)
    (Eventually.of_forall (fun n => by
      change 0 ≤ deficit J K (packedL r n) ω / volume n + b
      rw [← neg_le_iff_add_nonneg,le_div_iff₀ (volume_pos n)]
      linarith only [hb n]))
  simpa using hh

abbrev packedBox (r : ℕ) {n : ℕ} (i : Site n) : Box Cell where
  X := Site (packedL r n)
  finite := inferInstance
  p := locate r i
  edges := (torus (packedL r n)).edges

def Penalty (J K : ℝ) (w : Word Cell) (δ k : ℝ) (F : Finset Cell) :=
  ∀ (B : Box Cell) (m : Table B.X), m ∈ ensembles B.X → ContainsGrid B →
    Set.InjOn B.p F → (m (relabel B.p w)).re < -δ →
    ∃ a, inRegion B F a ∧ k ≤ a.improvement J K m

theorem inRegion.witness {B : Box Cell} {a : Adjustment B.X} (ha : inRegion B F a)
    (i : Bool) : ∃ x ∈ F, B.p x = a.f i := Finset.mem_image.mp (ha.2 i)

theorem bad_count (h : Interior J K) (hp : Penalty J K w δ k F)
    (hr : ∀ x ∈ F, Inside r x) {m : Table (Site (packedL r n))}
    (hm : m ∈ ensembles _) (s : Finset (Site n))
    (hs : ∀ i ∈ s, (m (relabel (locate r i) w)).re < -δ) :
    s.card * k ≤ boxPressure J K (packedL r n) * volume (packedL r n) -
      score J K (torus (packedL r n)).edges m := by
  have he (i : s) := hp (packedBox r i.val) m hm (fun _ _ => lattice_edge _ (origin _ _))
    (fun _ hx _ hy hxy => (locate_unique (hr _ hx) (hr _ hy) hxy).2) (hs _ i.property)
  choose a ha hb using he
  have hf (i j : s) (hn : i ≠ j) : Apart (a i).f (a j).f := by
    intro x y hxy
    obtain ⟨u,hu,he⟩ := (ha i).witness x
    obtain ⟨v,hv,hf⟩ := (ha j).witness y
    exact hn (Subtype.ext (locate_unique (hr _ hu) (hr _ hv) (he.trans (hxy.trans hf.symm))).1)
  obtain ⟨g,_,hg⟩ := exists_ground J K (torus (packedL r n)).edges
  rw [box_value hg]
  refine le_trans ?_ (batch_score h hm (simple_torus _) (torus_degree _) hg Finset.univ a
    (fun i _ j _ => hf i j) (fun i _ => (ha i).1))
  simpa using Finset.sum_le_sum (s := Finset.univ) (fun i _ => hb i)

theorem packed_penalty (h : Interior J K) (hp : Penalty J K w δ k F)
    (hd : 0 < δ) (hk : 0 < k) (hr : ∀ x ∈ F, Inside r x)
    {m : Table (Site (packedL r n))} (hm : m ∈ ensembles _) (s : Finset (Site n)) :
    0 ≤ boxPressure J K (packedL r n) * volume (packedL r n) -
      score J K (torus (packedL r n)).edges m +
      ∑ i ∈ s, k * (δ + (m (relabel (locate r i) w)).re) := by
  let bad (i : Site n) := (m (relabel (locate r i) w)).re < -δ
  have he := bad_count h hp hr hm (s.filter bad) (fun _ hi => (Finset.mem_filter.mp hi).2)
  have hl (i) (_ : i ∈ s) : -(if bad i then k else 0) ≤
      k * (δ + (m (relabel (locate r i) w)).re) := by
    split
    · have hb := (abs_le.mp ((Complex.abs_re_le_norm _).trans
        (ensemble_bound hm (relabel (locate r i) w)))).1
      nlinarith
    · next hh =>
      rw [neg_zero]
      exact mul_nonneg hk.le (by unfold bad at hh; linarith)
  have hh := Finset.sum_le_sum hl
  rw [Finset.sum_neg_distrib,← Finset.sum_filter,Finset.sum_const,nsmul_eq_mul] at hh
  linarith only [he,hh]

end Nematic
