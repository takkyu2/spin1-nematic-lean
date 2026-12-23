module

public import Nematic.Rays

/-!
# Factorization of central tests at extreme points
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace Nematic


variable {V : Type} {D : Set (Joint V)} {M : Joint V} {S : Set (Table V)} {U : Ultrafilter V}

def testSquare (T : Joint V →L[ℝ] Joint V) (c d : ℝ) : Joint V →L[ℝ] Joint V :=
  let F := c • ContinuousLinearMap.id ℝ (Joint V) + d • T
  F.comp F

theorem testSquare_apply (T : Joint V →L[ℝ] Joint V) (c d : ℝ) (M : Joint V) :
    testSquare T c d M = (c*c) • M + (2*c*d) • T M + (d*d) • T (T M) := by
  simp only [testSquare,ContinuousLinearMap.comp_apply,add_apply,
    smul_apply,ContinuousLinearMap.id_apply,map_add,map_smul]
  module

def Mirror (A : Mat) := Aᴴ = A ∧ A * A = 1

def Stable (U : Ultrafilter V) (S : Set (Table V)) :=
  ∀ A, Mirror A → ∀ c d : ℝ, ∀ η ∈ S, testSquare (push A) c d (remote U η) ∈ rays (slab U S)

theorem Stable.all (hs : ∀ η ∈ S, Local η) (h : Stable U S) {A : Mat}
    (ha : Mirror A) (c d : ℝ) {M : Joint V} (hm : M ∈ rays (slab U S)) :
    testSquare (push A) c d M ∈ rays (slab U S) := by
  obtain ⟨s,hs0,L,hL,rfl⟩ := hm
  rw [map_smul]
  apply rays_smul hs0
  let F := testSquare (push A) c d (V := V)
  have hc : IsClosed (rays (slab U S)) := rays_closed (slab_compact hs U) (fun _ => slab_unit hs)
  refine slab_induction hL (fun M => F M ∈ rays (slab U S))
    (hc.preimage F.continuous) ?_ (h A ha c d)
  intro x hx y hy a b ha hb hab
  rw [map_add,map_smul,map_smul]
  exact rays_convex convex_closedConvexHull hx hy ha hb hab

def evenPower (T : Joint V →L[ℝ] Joint V) (M : Joint V) : ℕ → Joint V
  | 0 => M
  | n+1 => T (T (evenPower T M n))

theorem power_zero {A : Mat} (ha : size A < 1) (hm : ∀ w l, ‖M w l‖ ≤ 1) :
    Tendsto (evenPower (push A) M) atTop (𝓝 0) := by
  have hn := size_nn A
  have hb (n : ℕ) (w : Word V) (l : List Ind) :
      ‖evenPower (push A) M n w l‖ ≤ (size A ^ 2)^n := by
    induction n generalizing w l with
    | zero => simpa [evenPower] using hm w l
    | succ n ih =>
      rw [evenPower,pow_succ]
      exact (push_bound A (push_bound A ih) w l).trans_eq (by ring)
  have he : size A ^ 2 < 1 := by nlinarith
  exact tendsto_pi_nhds.mpr fun w => tendsto_pi_nhds.mpr fun l =>
    squeeze_zero_norm (fun n => hb n w l) (tendsto_pow_atTop_nhds_zero_of_lt_one (sq_nonneg _) he)

/-- The telescoping remainder tends to zero coordinatewise. Each summand is
obtained by two successive squares, of 1+T and of 1-T. -/
theorem complement_square (hc : Convex ℝ D) (hk : IsClosed (rays D)) (hm : M ∈ D)
    (T : Joint V →L[ℝ] Joint V)
    (ht : ∀ P ∈ rays D, T (T P) ∈ rays D)
    (hd : ∀ P ∈ rays D, P - T (T P) - (T (T P) - T (T (T (T P)))) ∈ rays D)
    (hz : Tendsto (evenPower T M) atTop (𝓝 0)) : M - T (T M) ∈ rays D := by
  have hp (n : ℕ) : evenPower T M n ∈ rays D := by
    induction n with
    | zero => exact rays_self hm
    | succ n ih => exact ht _ ih
  have hs (n : ℕ) : M - T (T M) - (evenPower T M n - evenPower T M (n+1)) ∈ rays D := by
    induction n with
    | zero => simpa only [evenPower,sub_self,zero_smul] using rays_smul (t := 0) le_rfl (rays_self hm)
    | succ n ih =>
      have h := rays_add hc ih (hd _ (hp n))
      simp only [evenPower] at h ⊢
      convert h using 1
      abel
  have h := hk.mem_of_tendsto
    ((tendsto_const_nhds (x := M - T (T M))).sub (hz.sub (hz.comp (tendsto_add_atTop_nat 1))))
    (Eventually.of_forall hs)
  simpa using h

theorem Stable.split (hs : ∀ η ∈ S, Local η) (h : Stable U S)
    (hm : M ∈ slab U S) {A : Mat} (ha : Mirror A) (d : ℝ) (hd : size (d • A) < 1) :
    M + push (d • A) M ∈ rays (slab U S) ∧ M - push (d • A) M ∈ rays (slab U S) := by
  let T := push (d • A) (V := V)
  have hc : Convex ℝ (slab U S) := convex_closedConvexHull
  have hk := rays_closed (slab_compact hs U) (fun _ => slab_unit hs)
  have ht (P : Joint V) (hp : P ∈ rays (slab U S)) : T (T P) ∈ rays (slab U S) := by
    simpa only [testSquare_apply,zero_mul,mul_zero,zero_smul,zero_add,T,push_smul,
      map_smul,smul_smul] using h.all hs ha 0 d hp
  have hpos (P : Joint V) (hp : P ∈ rays (slab U S)) :
      P + T P + T P + T (T P) ∈ rays (slab U S) := by
    convert h.all hs ha 1 d hp using 1
    rw [testSquare_apply]
    simp only [T,push_smul,map_smul]
    module
  have hneg (P : Joint V) (hp : P ∈ rays (slab U S)) :
      P - T P - T P + T (T P) ∈ rays (slab U S) := by
    convert h.all hs ha 1 (-d) hp using 1
    rw [testSquare_apply]
    simp only [T,push_smul,map_smul]
    module
  have hh : M - T (T M) ∈ rays (slab U S) := by
    refine complement_square hc hk hm T ht ?_ (power_zero hd (slab_bound hs hm))
    intro P hp
    convert hpos _ (hneg _ hp) using 1
    simp only [map_add,map_sub]
    abel
  constructor
  · convert rays_smul (by norm_num : (0 : ℝ) ≤ 1/2)
      (rays_add hc (hpos _ (rays_self hm)) hh) using 1
    change M + T M = _
    module
  · convert rays_smul (by norm_num : (0 : ℝ) ≤ 1/2)
      (rays_add hc (hneg _ (rays_self hm)) hh) using 1
    change M - T M = _
    module

theorem Stable.mirror (hs : ∀ η ∈ S, Local η) (h : Stable U S)
    (hm : M ∈ (slab U S).extremePoints ℝ) {A : Mat} (ha : Mirror A) (w : Word V) (l : List Ind) :
    push A M w l = push A M [] [] * M w l := by
  let d := (size A + 1)⁻¹
  have hn := size_nn A
  have hd : 0 < d := by unfold d; positivity
  have hl : size (d • A) < 1 := by
    have he : size (d • A) = d * size A := by
      simp only [size,Matrix.smul_apply,norm_smul,Real.norm_eq_abs,abs_of_pos hd,Finset.mul_sum]
    rw [he,show d = (size A+1)⁻¹ from rfl,inv_mul_lt_iff₀ (by linarith : 0 < size A + 1),mul_one]
    linarith
  obtain ⟨hp,hq⟩ := h.split hs hm.1 ha d hl
  have hN := push_bound (d • A) (slab_bound hs hm.1) [] []
  rw [mul_one] at hN
  have he := split_extreme (fun _ => slab_unit hs) hm (hN.trans_lt hl) hp hq w l
  rw [push_smul,Pi.smul_apply,Pi.smul_apply,Pi.smul_apply,Pi.smul_apply,
    Complex.real_smul,Complex.real_smul,mul_assoc] at he
  exact mul_left_cancel₀ (Complex.ofReal_ne_zero.mpr hd.ne') he

end Nematic
