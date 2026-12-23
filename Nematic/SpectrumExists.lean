module

public import Nematic.ProbeSite

/-!
# Nonempty joint approximate spectrum on local vectors
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace Nematic


namespace Probe
variable {V X : Type} [Fintype X] {M N : Joint V} {A : Mat}
  {ω : Table V} {U : Ultrafilter V}

theorem projection (h : Local ω) (ha : Uniaxial (remote U ω)) (hu : Escapes U)
    (hp : Mirror A) (f : X ↪ V) (D : Op X) :
    push (effect A) (view (remote U ω) f D) ∈ rays (hull (remote U ω)) := by
  have hc := rays_closed (compact ha) (fun _ => unit)
  apply hc.mem_of_tendsto (extra_limit h ha f D (effect A))
  have hh : ∀ᶠ x in U, x ∉ Set.range f :=
    hu (show ∀ᶠ x in cofinite, x ∉ Set.range f from (Set.finite_range f).compl_mem_cofinite)
  filter_upwards [hh] with x hx
  obtain ⟨j,B,he⟩ := add_projector ha f D x hx (effect_proj hp)
  rw [he]
  exact ray h ha _ _

theorem trace (h : Local ω) (f : X ↪ V) (D : Op X) :
    push 1 (view (remote U ω) f D) = view (remote U ω) f D := by
  funext w l
  rw [push_one]
  simp only [view,tested]
  rw [Finset.sum_comm]
  simp only [Finset.sum_comm (s := Finset.univ (α := C)),← Finset.mul_sum,h.remote_trace]

theorem plus (h : Local ω) (ha : Uniaxial (remote U ω)) (hu : Escapes U)
    (hp : Mirror A) (hn : N ∈ hull (remote U ω)) :
    N + push A N ∈ rays (hull (remote U ω)) := by
  have hc := rays_closed (compact ha) (fun _ => unit)
  refine closedConvexHull_min (s := samples (remote U ω))
    (t := {T | T + push A T ∈ rays (hull (remote U ω))}) ?_ ?_
    (hc.preimage (continuous_id.add (push A).continuous)) hn
  · rintro T ⟨_,X,hX,f,D,rfl⟩
    have he : effect A = (1/2:ℝ) • (1 + A) := by
      ext i j
      simp only [effect,Matrix.smul_apply,smul_eq_mul,Complex.real_smul,
        Complex.ofReal_div,Complex.ofReal_one,Complex.ofReal_ofNat]
    have ht := rays_smul (show (0:ℝ) ≤ 2 by norm_num) (projection h ha hu hp f D)
    rw [he,push_smul,push_add,trace h,smul_smul,show (2:ℝ)*(1/2) = 1 by norm_num,one_smul] at ht
    exact ht
  intro P hP Q hQ a b h1 h2 _
  simp only [Set.mem_ofPred_eq,map_add,map_smul] at *
  rw [add_add_add_comm,← smul_add,← smul_add]
  exact rays_add convex_closedConvexHull (rays_smul h1 hP) (rays_smul h2 hQ)

theorem split (h : Local ω) (ha : Uniaxial (remote U ω)) (hu : Escapes U)
    (hm : N ∈ (hull (remote U ω)).extremePoints ℝ)
    (hp : Mirror A) (w : Word V) (l : List Ind) :
    push A N w l = push A N [] [] * N w l := by
  let d := (size A + 1)⁻¹
  have hn := size_nn A
  have hd : 0 < d := by unfold d; positivity
  have hd' : 0 ≤ 1-d := sub_nonneg.mpr (inv_le_one_of_one_le₀ (by linarith : 1 ≤ size A+1))
  have hN : ‖(d • push A N) [] []‖ < 1 := by
    change ‖d • (push A N [] [])‖ < 1
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos hd]
    refine (mul_le_mul_of_nonneg_left (push_bound A (bound ha hm.1) _ _) hd.le).trans_lt ?_
    rw [mul_one,show d = (size A+1)⁻¹ from rfl,inv_mul_lt_iff₀ (by linarith : 0 < size A+1),mul_one]
    linarith
  have hc : Convex ℝ (hull (remote U ω)) := convex_closedConvexHull
  have hx : N + d • push A N ∈ rays (hull (remote U ω)) := by
    convert rays_add hc (rays_smul hd' (rays_self hm.1))
      (rays_smul hd.le (plus h ha hu hp hm.1)) using 1
    module
  have hneg := plus h ha hu hp.neg hm.1
  have hn' : push (-A) N = -push A N := by ext : 2; simp [push_apply]
  rw [hn'] at hneg
  have hy : N - d • push A N ∈ rays (hull (remote U ω)) := by
    convert rays_add hc (rays_smul hd' (rays_self hm.1))
      (rays_smul hd.le hneg) using 1
    module
  have he := split_extreme (fun _ => unit) hm hN hx hy w l
  simp only [Pi.smul_apply,Complex.real_smul,mul_assoc] at he
  exact mul_left_cancel₀ (Complex.ofReal_ne_zero.mpr hd.ne') he

theorem zero_error (h : Local ω) (ha : Uniaxial (remote U ω)) (hu : Escapes U)
    (hm : N ∈ (hull (remote U ω)).extremePoints ℝ) :
    residual (N []) (fun i => N [] [i]) = 0 := by
  apply Finset.sum_eq_zero
  intro i _
  have he : factorErr N [] [i.swap] i = 0 :=
    factor_err_zero [] [i.swap] (fun A hp => sub_eq_zero.mpr (split h ha hu hm hp [] [i.swap])) i
  have hh : N [] [i.swap,i] = N [] [i] * N [] [i.swap] := sub_eq_zero.mp he
  rw [hh,unit hm.1,mul_one,sub_right_comm,sub_self,zero_sub,neg_add_cancel,Complex.zero_re]

theorem residual_lower (r : Ind → ℂ) (ε : ℝ) (hn : N ∈ hull M)
    (h : ∀ (X : Type) (hX : Fintype X) (f : X ↪ V) (D : Op X),
      let z := @tested V X hX M f D
      z [] = 1 → ε ≤ residual z r) : ε ≤ residual (N []) r := by
  refine closedConvexHull_min (s := samples M) (t := {T | ε ≤ residual (T []) r}) ?_ ?_
    (isClosed_le continuous_const ((continuous_residual r).comp (continuous_apply []))) hn
  · rintro T ⟨hT,X,hX,f,D,rfl⟩
    exact h X hX f D hT
  intro P hP Q hQ a b h1 h2 h3
  change ε ≤ residual (a • P [] + b • Q []) r
  rw [residual_mix]
  exact (show ε = a*ε+b*ε by rw [← add_mul,h3,one_mul]).le.trans
    (add_le_add (mul_le_mul_of_nonneg_left (show ε ≤ residual (P []) r from hP) h1)
      (mul_le_mul_of_nonneg_left (show ε ≤ residual (Q []) r from hQ) h2))

theorem exists_value (h : Local ω) (ha : Uniaxial (remote U ω)) (hu : Escapes U) :
    ∃ r, ApproxValue (remote U ω) r := by
  obtain ⟨N,hn⟩ := (compact ha).extremePoints_nonempty (inhabited_hull h U)
  refine ⟨fun i => N [] [i],?_⟩
  intro ε he
  by_contra hx
  have hp : ε ≤ residual (N []) (fun i => N [] [i]) := by
    refine residual_lower _ _ hn.1 ?_
    intro X hX f D z hz
    exact le_of_not_gt fun hl => hx ⟨X,hX,f,D,hz,hl⟩
  rw [zero_error h ha hu hn] at hp
  exact (not_lt_of_ge hp) he

end Probe

theorem Uniaxial.spectrum {V : Type} {ω : Table V} {U : Ultrafilter V}
    (ha : Uniaxial (remote U ω)) (h : Local ω) (hu : Escapes U) :
    AxialSpectrum (remote U ω) := ⟨Probe.exists_value h ha hu,ha.value_axis⟩

end Nematic
