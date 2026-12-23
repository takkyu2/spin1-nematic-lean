module

public import Nematic.Selector

/-!
# Joint law under positive conditioning of a fixed state
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace Nematic


variable {V : Type} {ω η : Table V} {U : Ultrafilter V} {A : Mat} {M : Joint V}

theorem selected_plus (hu : Escapes U) (ha : Mirror A) (h : M ∈ slab U (selected ω)) :
    M + push A M ∈ rays (slab U (selected ω)) := by
  have hl : ∀ η ∈ selected ω, Local η := fun _ h => h.1
  have hc := rays_closed (slab_compact hl U) (fun _ => slab_unit hl)
  refine slab_induction h (fun N => N + push A N ∈ rays (slab U (selected ω)))
    (hc.preimage (continuous_id.add (push A).continuous)) ?_ ?_
  · intro x hx y hy a b ha hb _
    rw [map_add,map_smul,map_smul,add_add_add_comm,← smul_add,← smul_add]
    exact rays_add convex_closedConvexHull (rays_smul ha hx) (rays_smul hb hy)
  intro η hη
  obtain ⟨t,ht,ξ,hξ,he⟩ := selected_effect hη hu ha
  have hr : Consistent U (remote U η) := hη.1.remote_tendsto U
  have hk : Consistent U (remote U ξ) := hξ.1.remote_tendsto U
  refine ⟨2*t,mul_nonneg (by norm_num) ht,remote U ξ,
    subset_closedConvexHull (s := remote U '' selected ω) ⟨ξ,hξ,rfl⟩,?_⟩
  refine (hr.add (hr.push A)).ext (hk.scale _) ?_
  intro w
  have hv : push A (remote U η) w [] = atInfinity U A η w :=
    tendsto_nhds_unique (hη.1.push_limit U w A) (hη.1.valid.infinity U A w)
  rw [infinity_effect hη.1.valid] at he
  have hw := congrArg (fun n : Table V => n w) he
  change η w + push A (remote U η) w [] = (2*t) • ξ w
  rw [hv,mul_smul]
  simp only [Pi.add_apply,Pi.smul_apply] at hw
  rw [← hw,smul_smul,show (2:ℝ)*(1/2) = 1 by norm_num,one_smul]

theorem selected_mirror (hu : Escapes U) (hm : M ∈ (slab U (selected ω)).extremePoints ℝ)
    (ha : Mirror A) (w : Word V) (l : List Ind) :
    push A M w l = push A M [] [] * M w l := by
  have hl : ∀ η ∈ selected ω, Local η := fun _ h => h.1
  let d := (size A + 1)⁻¹
  have hn := size_nn A
  have hd : 0 < d := by unfold d; positivity
  have hd' : 0 ≤ 1-d := sub_nonneg.mpr (inv_le_one_of_one_le₀ (by linarith : 1 ≤ size A+1))
  have hN : ‖(d • push A M) [] []‖ < 1 := by
    change ‖d • (push A M [] [])‖ < 1
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos hd]
    refine (mul_le_mul_of_nonneg_left (push_bound A (slab_bound hl hm.1) _ _) hd.le).trans_lt ?_
    rw [mul_one,show d = (size A+1)⁻¹ from rfl,inv_mul_lt_iff₀ (by linarith : 0 < size A+1),mul_one]
    linarith
  have hc : Convex ℝ (slab U (selected ω)) := convex_closedConvexHull
  have hp : M + d • push A M ∈ rays (slab U (selected ω)) := by
    convert rays_add hc (rays_smul hd' (rays_self hm.1))
      (rays_smul hd.le (selected_plus hu ha hm.1)) using 1
    module
  have hneg := selected_plus hu ha.neg hm.1
  have hn' : push (-A) M = -push A M := by ext : 2; simp [push_apply]
  rw [hn'] at hneg
  have hq : M - d • push A M ∈ rays (slab U (selected ω)) := by
    convert rays_add hc (rays_smul hd' (rays_self hm.1))
      (rays_smul hd.le hneg) using 1
    module
  have he := split_extreme (fun _ => slab_unit hl) hm hN hp hq w l
  simp only [Pi.smul_apply,Complex.real_smul,mul_assoc] at he
  exact mul_left_cancel₀ (Complex.ofReal_ne_zero.mpr hd.ne') he

theorem selected_product (hu : Escapes U)
    (hm : M ∈ (slab U (selected ω)).extremePoints ℝ) : ProductForm M := by
  intro w l
  induction l using List.reverseRecOn with
  | nil => simp
  | append_singleton l i ih =>
    have he : factorErr M w l i = 0 := factor_err_zero w l
      (fun _ ha => sub_eq_zero.mpr (selected_mirror hu hm ha w l)) i
    rw [show M w (l ++ [i]) = _ from sub_eq_zero.mp he,ih,List.map_append,List.prod_append]
    simp [mul_comm,mul_left_comm]

theorem selected_axis (hw : Local ω) (hs : ∀ η ∈ selected ω, Signed η)
    (hu : Escapes U) : Uniaxial (remote U ω) := by
  have hl : ∀ η ∈ selected ω, Local η := fun _ h => h.1
  have hm : remote U ω ∈ slab U (selected ω) :=
    subset_closedConvexHull (s := remote U '' selected ω) ⟨ω,selected_self hw,rfl⟩
  rw [← closure_convexHull_extremePoints (slab_compact hl U) convex_closedConvexHull] at hm
  apply closure_minimal (convexHull_min _ convex_closedConvexHull) isClosed_closedConvexHull hm
  intro M hM
  have hf := selected_product hu hM
  obtain ⟨u,n,hu,hn,he⟩ := (oriented_center hs hM.1 hu hf).axis_form
  refine subset_closedConvexHull ⟨_,u,n,slab_local hl hM.1,hu,hn,?_⟩
  intro w l
  rw [hf w l]
  have hfun : (fun i => M [] [i]) = axis u n := funext fun i => he i
  rw [hfun]

end Nematic
