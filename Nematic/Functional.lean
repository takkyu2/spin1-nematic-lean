module

public import Nematic.Zone
public import Mathlib.Analysis.CStarAlgebra.ContinuousMap

/-!
# Positive averages on the dual torus and their weak limits
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace Nematic


namespace Spectral
abbrev Functional := Symbol →ₗ[ℝ] ℝ

def Increasing (M : Functional) := ∀ f g : Symbol, (∀ x, f x ≤ g x) → M f ≤ M g

theorem mono_of_positive {M : Functional}
    (h : ∀ f : Symbol, (∀ x, 0 ≤ f x) → 0 ≤ M f) : Increasing M := by
  intro f g hfg
  have hh := h (g-f) (fun x => sub_nonneg.mpr (hfg x))
  rwa [map_sub,sub_nonneg] at hh

theorem Increasing.pos {M : Functional} (h : Increasing M)
    {f : Symbol} (hf : ∀ x, 0 ≤ f x) : 0 ≤ M f := (map_zero M).symm.le.trans (h _ _ hf)

theorem Increasing.bound {M : Functional} (h : Increasing M) (f : Symbol) :
    |M f| ≤ ‖f‖ * M 1 := by
  have hl := h ((-‖f‖) • (1 : Symbol)) f fun x => by
    change -‖f‖ * 1 ≤ f x
    rw [mul_one]
    exact (abs_le.mp ((Real.norm_eq_abs _).symm.le.trans (f.norm_coe_le_norm x))).1
  have hr := h f (‖f‖ • (1 : Symbol)) fun x => by
    change f x ≤ ‖f‖ * 1
    rw [mul_one]
    exact (abs_le.mp ((Real.norm_eq_abs _).symm.le.trans (f.norm_coe_le_norm x))).2
  rw [map_smul,smul_eq_mul,neg_mul] at hl
  rw [map_smul,smul_eq_mul] at hr
  exact abs_le.mpr ⟨hl,hr⟩

def along : Ultrafilter ℕ := Ultrafilter.of atTop
theorem along_le : (along : Filter ℕ) ≤ atTop := Ultrafilter.of_le _

structure Cluster (S : ℕ → Functional) (M : Functional) : Prop where
  inc : Increasing M
  conv : ∀ f, Tendsto (fun n => S n f) along (𝓝 (M f))

theorem cluster (S : ℕ → Functional) (hp : ∀ n, Increasing (S n))
    {m : ℝ} (hm : ∀ n, S n 1 = m) : ∃ M, Cluster S M := by
  have hh (f : Symbol) : ∃ r, Tendsto (fun n => S n f) along (𝓝 r) := by
    have hu : Set.Icc (-(‖f‖ * m)) (‖f‖ * m) ∈ along.map (fun n => S n f) := by
      change ∀ᶠ n in along, S n f ∈ _
      exact Eventually.of_forall fun n => abs_le.mp (by rw [← hm n]; exact (hp n).bound _)
    obtain ⟨r,_,hr⟩ := isCompact_Icc.ultrafilter_le_nhds' _ hu
    exact ⟨r,hr⟩
  choose q hq using hh
  let M : Functional := {
    toFun := q
    map_add' := fun x y => tendsto_nhds_unique (hq (x+y)) (by
      simpa only [map_add] using (hq x).add (hq y))
    map_smul' := fun c f => tendsto_nhds_unique (hq (c • f)) (by
      simpa only [map_smul,RingHom.id_apply,smul_eq_mul] using (hq f).const_mul c) }
  exact ⟨M,fun _ _ h => le_of_tendsto_of_tendsto (hq _) (hq _)
    (Eventually.of_forall fun n => hp n _ _ h),hq⟩

theorem Cluster.value {S : ℕ → Functional} {M : Functional} (h : Cluster S M)
    (f : Symbol) {x : ℝ} (hx : Tendsto (fun n => S n f) atTop (𝓝 x)) : M f = x :=
  tendsto_nhds_unique (h.conv _) (hx.mono_left along_le)

def weighted (M : Functional) (g : Symbol) : Functional where
  toFun f := M (g*f)
  map_add' _ _ := by rw [mul_add,map_add]
  map_smul' _ _ := by rw [mul_smul_comm,map_smul,RingHom.id_apply]

theorem Increasing.weighted {M : Functional} (h : Increasing M) {g : Symbol}
    (hg : ∀ k, 0 ≤ g k) : Increasing (Spectral.weighted M g) :=
  fun _ _ hf => h _ _ fun k => mul_le_mul_of_nonneg_left (hf k) (hg k)

end Spectral
end Nematic
