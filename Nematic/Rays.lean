module

public import Nematic.Slab
public import Mathlib.Topology.Maps.Proper.Basic
public import Mathlib.Tactic.Module

/-!
# Closed cones and splitting at extreme joint states
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace Nematic


variable {V : Type} {D : Set (Joint V)} {M N : Joint V}

/-- Allow subnormalized moment arrays so the positive cone is closed under scaling. -/
def rays (D : Set (Joint V)) : Set (Joint V) := {N | ∃ t : ℝ, 0 ≤ t ∧ ∃ M ∈ D, N = t • M}

theorem rays_self (h : M ∈ D) : M ∈ rays D := ⟨1,zero_le_one,M,h,by simp⟩

theorem rays_smul {t : ℝ} (ht : 0 ≤ t) (h : M ∈ rays D) : t • M ∈ rays D := by
  obtain ⟨s,hs,L,hL,rfl⟩ := h
  exact ⟨t*s,mul_nonneg ht hs,L,hL,(smul_smul _ _ _)⟩

theorem rays_add (hc : Convex ℝ D) (h : M ∈ rays D) (k : N ∈ rays D) :
    M + N ∈ rays D := by
  obtain ⟨a,ha,L,hL,rfl⟩ := h
  obtain ⟨b,hb,R,hR,rfl⟩ := k
  rcases ha.eq_or_lt with e|ha
  · subst a
    simpa only [zero_smul,zero_add] using rays_smul hb (rays_self hR)
  have hp := add_pos_of_pos_of_nonneg ha hb
  refine ⟨a+b,hp.le,_,hc hL hR (div_nonneg ha.le hp.le)
    (div_nonneg hb hp.le) (by rw [← add_div,div_self hp.ne']),?_⟩
  rw [smul_add,smul_smul,smul_smul,mul_div_cancel₀ _ hp.ne',mul_div_cancel₀ _ hp.ne']

theorem rays_convex (hc : Convex ℝ D) : Convex ℝ (rays D) :=
  fun _ h _ k _ _ ha hb _ => rays_add hc (rays_smul ha h) (rays_smul hb k)

theorem rays_closed (hk : IsCompact D) (hu : ∀ P ∈ D, P [] [] = 1) : IsClosed (rays D) := by
  let _ : CompactSpace D := isCompact_iff_compactSpace.mp hk
  let C := {p : Joint V × D | 0 ≤ (p.1 [] []).re ∧ p.1 = (p.1 [] []).re • (p.2 : Joint V)}
  have he : rays D = Prod.fst '' C := by
    ext N
    constructor
    · rintro ⟨t,ht,M,hm,rfl⟩
      refine ⟨⟨t • M,⟨M,hm⟩⟩,?_,rfl⟩
      simp [C,hu M hm,ht]
    · rintro ⟨⟨K,⟨L,hl⟩⟩,⟨h1,h2⟩,rfl⟩
      exact ⟨_,h1,L,hl,h2⟩
  rw [he]
  apply isClosedMap_fst_of_compactSpace
  exact (isClosed_le continuous_const (show Continuous (fun p : Joint V × D => (p.1 [] []).re)
    by fun_prop)).inter (isClosed_eq continuous_fst
      (show Continuous (fun p : Joint V × D => (p.1 [] []).re • (p.2 : Joint V)) by fun_prop))

theorem rays_pos (hu : ∀ P ∈ D, P [] [] = 1) (h : M ∈ rays D) (hp : 0 < (M [] []).re) :
    ((M [] []).re)⁻¹ • M ∈ D := by
  obtain ⟨a,ha,P,hP,rfl⟩ := h
  simp only [Pi.smul_apply,hu _ hP,Complex.real_smul,mul_one,Complex.ofReal_re] at hp ⊢
  rwa [inv_smul_smul₀ hp.ne']

theorem split_extreme (hu : ∀ P ∈ D, P [] [] = 1) (h : M ∈ D.extremePoints ℝ)
    (hN : ‖N [] []‖ < 1) (hp : M + N ∈ rays D) (hm : M - N ∈ rays D) :
    ∀ w l, N w l = N [] [] * M w l := by
  obtain ⟨a,_,P,hP,ha⟩ := hp
  obtain ⟨b,_,Q,hQ,hb⟩ := hm
  have huM := hu M h.1
  have ha' := congrArg (fun T : Joint V => (T [] []).re) ha
  have hb' := congrArg (fun T : Joint V => (T [] []).re) hb
  simp [huM,hu P hP,hu Q hQ] at ha' hb'
  have hs := abs_lt.mp ((Complex.abs_re_le_norm _).trans_lt hN)
  have ha0 : 0 < a/2 := by linarith
  have hb0 : 0 < b/2 := by linarith
  have eq : a • P + b • Q = (2 : ℝ) • M := by rw [← ha,← hb]; module
  have he : P = M := by
    apply h.2 hP hQ
    exact ⟨a/2,b/2,ha0,hb0,by linarith,by
      rw [div_eq_mul_inv,div_eq_mul_inv, mul_comm a,mul_comm b,
        mul_smul,mul_smul,← smul_add,eq,inv_smul_smul₀ (by norm_num : (2 : ℝ) ≠ 0)]⟩
  subst P
  have hf (w l) : M w l + N w l = (a : ℂ) * M w l :=
    congrArg (fun T : Joint V => T w l) ha
  have ho := hf [] []
  rw [huM,mul_one] at ho
  intro w l
  linear_combination hf w l - M w l * ho

end Nematic
