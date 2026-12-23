module

public import Nematic.Packing
public import Nematic.BatchScore
public import Nematic.Signs

/-!
# Uniform cost of a negative parity-preserving test
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace Nematic


variable {J K : ℝ} {w : Word Cell} {δ : ℝ}

def Routed (w : Word Cell) :=
  ∀ (B : ℕ → Box Cell) (m : Samples B), Aligned lattice m →
    ∃ T, Walk m T ∧ Realizes B w T

theorem route_pair {x y : Cell} (h : x ≠ y) (a b : C) : Routed [(x,a,b),(y,a,b)] :=
  fun _ _ hm => hm.pair lattice_connected h a b

theorem route_cycle {x y z : Cell} (h : x ≠ y) (k : y ≠ z) (l : x ≠ z) (a b c : C) :
    Routed [(x,a,b),(y,b,c),(z,c,a)] :=
  fun _ _ hm => hm.cycle lattice_connected h k l a b c

theorem Routed.no_uniform_gap (h : Routed w) {B : ℕ → Box Cell} {m : Samples B}
    (hm : Aligned lattice m) (hd : 0 < δ)
    (hw : ∀ n, (m n (relabel (B n).p w)).re < -δ) : False := by
  obtain ⟨T,ht,hr⟩ := h B m hm
  have hv := ht.2.travel hm.normal.prob (fun n => deviation_test (hm.normal.rep n) (T n)) T
  obtain ⟨n,hf,hg⟩ := (hr.and (hv.eventually (gt_mem_nhds hd))).exists
  have he := Follows.lower (hm.normal.rep n) hf
  rw [(hm.normal.rep n).word] at he
  change mean (travel (law (m n)) (T n)) (fun σ => deviation (m n) σ ((T n) σ)) < δ at hg
  linarith only [hg,he,hw n]

def inRegion (B : Box Cell) (F : Finset Cell) (a : Adjustment B.X) :=
  Joins B.edges a.f ∧ ∀ i, a.f i ∈ F.image B.p

def ContainsGrid (B : Box Cell) :=
  ∀ x y, lattice.Adj x y → (B.p x,B.p y) ∈ B.edges ∨ (B.p y,B.p x) ∈ B.edges

theorem aligned_of_small_gains (h : Interior J K) {B : ℕ → Box Cell} {m : Samples B}
    (hm : Normal m) (hg : ∀ n, ContainsGrid (B n))
    {F : ℕ → Finset Cell} (hF : ∀ x, ∀ᶠ n in atTop, x ∈ F n)
    (hi : ∀ n, Set.InjOn (B n).p (F n)) {e : ℕ → ℝ} (he : Tendsto e atTop (𝓝 0))
    (hall : ∀ n a, inRegion (B n) (F n) a → a.improvement J K (m n) ≤ e n) :
    Aligned lattice m := by
  have hs (x y : Cell) (hne : x ≠ y) : ∀ᶠ n in atTop, (B n).p x ≠ (B n).p y := by
    filter_upwards [hF x,hF y] with n hx hy
    exact fun he => hne (hi n hx hy he)
  refine ⟨hm,hs,?_⟩
  intro x y hxy u hu
  refine Controlled.walk ?_ hm hu
  let r := rate J K u
  have hr : 0 < r := h.rate_pos _
  let c := 8 * ∑ v, rate J K v
  refine ⟨c/r,fun n => e n / r,by simpa using he.div_const r,?_⟩
  filter_upwards [hF x,hF y,hs x y hxy.ne] with n hx hy hne
  refine ⟨hne,?_⟩
  intro t ht
  let a : Adjustment (B n).X := ⟨pairEmb hne,u,t,ht⟩
  have ha : inRegion (B n) (F n) a := by
    refine ⟨hg n x y hxy,?_⟩
    intro i
    cases i
    · exact Finset.mem_image_of_mem _ hx
    · exact Finset.mem_image_of_mem _ hy
  have hh := hall n a ha
  rw [← mul_le_mul_iff_right₀ hr,show r * (c/r*t + e n/r) = c*t + e n by field_simp]
  exact sub_le_iff_le_add'.mp hh

theorem uniform_penalty (h : Interior J K) (hw : Routed w) (hd : 0 < δ) :
    ∃ F : Finset Cell, ∃ k : ℝ, 0 < k ∧
      ∀ (B : Box Cell) (m : Table B.X), m ∈ ensembles B.X → ContainsGrid B →
        Set.InjOn B.p F → (m (relabel B.p w)).re < -δ →
        ∃ a, inRegion B F a ∧ k ≤ a.improvement J K m := by
  by_contra! hf
  obtain ⟨v,hv⟩ := exists_surjective_nat Cell
  let F := fun n => (Finset.range (n+1)).image v
  let e := fun n : ℕ => ((n : ℝ) + 1)⁻¹
  have he : Tendsto e atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (tendsto_atTop_add_const_right _ 1 tendsto_natCast_atTop_atTop)
  have hl (x) : ∀ᶠ n in atTop, x ∈ F n := by
    obtain ⟨k,rfl⟩ := hv x
    filter_upwards [eventually_ge_atTop k] with n hn
    exact Finset.mem_image_of_mem _ (Finset.mem_range.mpr (Nat.lt_succ_of_le hn))
  choose B m hm hg hi hh ha using fun n => hf (F n) (e n) (by unfold e; positivity)
  have hal := aligned_of_small_gains h (m := m) hm hg hl hi he
    (fun n a h => (ha n a h).le)
  exact hw.no_uniform_gap hal hd hh

end Nematic
