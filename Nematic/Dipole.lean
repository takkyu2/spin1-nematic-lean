module

public import Nematic.Axis

/-!
# No dipole insertion between arbitrary local operators
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace Nematic


variable {V : Type} {M : Joint V} {ω : Table V} {U : Ultrafilter V}
  {J K : ℝ} {B : ℕ → Box V} {G : SimpleGraph V}

theorem axis_symm (p : ℝ) (n : C → ℝ) (a b : C) : axis p n (a,b) = axis p n (b,a) := by
  by_cases h : a = b
  · rw [h]
  simp only [axis,ite_eq_right h,ite_eq_right (Ne.symm h),mul_assoc,mul_comm (n a) (n b)]

theorem Uniaxial.symm (h : Uniaxial M) (w : Word V) (a b : C) :
    M w [(a,b)] = M w [(b,a)] := by
  refine closedConvexHull_min (t := {N : Joint V | N w [(a,b)] = N w [(b,a)]})
    ?_ ?_ (isClosed_eq (by fun_prop) (by fun_prop)) h
  · rintro N ⟨η,p,n,_,_,_,he⟩
    simp only [Set.mem_ofPred_eq,he,List.map_cons,List.map_nil,axis_symm p n a b]
  intro P hP Q hQ x y _ _ _
  simp only [Set.mem_ofPred_eq,Pi.add_apply,Pi.smul_apply] at *
  rw [hP,hQ]

theorem Uniaxial.spin_zero (h : Uniaxial M) (w : Word V) (a : C) :
    push (spin a) M w [] = 0 := by
  simp [push_apply,spin,Fintype.sum_prod_type,Matrix.single_apply,
    ite_and,ite_mul,sub_mul,Finset.sum_sub_distrib,h.symm w (a+2) (a+1)]

theorem spin_word (h : Local ω)
    (hr : ∀ U : Ultrafilter V, Escapes U → Uniaxial (remote U ω))
    (w v : Word V) (a : C) :
    Tendsto (fun x => ∑ i : Ind, spin a i.1 i.2 * ω (w ++ [(x,i)] ++ v)) cofinite (𝓝 0) := by
  refine (tendsto_iff_ultrafilter _ _ _).mpr ?_
  intro U hu
  have he := h.push_limit U (w ++ v) (spin a)
  rw [(hr U hu).spin_zero] at he
  apply he.congr'
  filter_upwards [Escapes.avoid hu (sites v)] with x hx
  simp only [tailAt,h.central hx]

theorem list_zero {X Y : Type} (l : Filter X) (F : List Y) (f : X → Y → ℂ)
    (h : ∀ a, Tendsto (fun x => f x a) l (𝓝 0)) :
    Tendsto (fun x => (F.map (f x)).sum) l (𝓝 0) := by
  induction F with
  | nil => simpa using (tendsto_const_nhds (x := (0 : ℂ)) (f := l))
  | cons a F ih => simpa only [List.map_cons,List.sum_cons,zero_add] using (h a).add ih

theorem no_dipole (h : Local ω) (hr : ∀ U : Ultrafilter V, Escapes U → Uniaxial (remote U ω)) :
    NoDipole ω := by
  intro D F a
  unfold insertion
  refine list_zero _ D _ fun d => list_zero _ F _ fun f => ?_
  simpa only [mul_zero] using (spin_word h hr d.2 f.2 a).const_mul (d.1 * f.1)

theorem no_spin_pair (h : Local ω)
    (hr : ∀ U : Ultrafilter V, Escapes U → Uniaxial (remote U ω))
    (y : V) (A : Mat) (b : C) :
    Tendsto (fun x => two ω y x A (spin b)) cofinite (𝓝 0) := by
  have he := tendsto_finsetSum (Finset.univ : Finset Ind) fun i _ =>
    (spin_word h hr [(y,i)] [] b).const_mul (A i.1 i.2)
  simpa only [two,List.append_nil,List.cons_append,List.nil_append,mul_assoc,
    Finset.mul_sum,mul_zero,Finset.sum_const_zero] using he

theorem selection (hjk : Interior J K) (hg : G.Connected) (ha : Approximates G B)
    (hw : Limit J K B ω) :
    Local ω ∧ NoDipole ω ∧
    (∀ x : V, ∀ a b, Tendsto (fun y => two ω x y (spin a) (spin b)) cofinite (𝓝 0)) ∧
    ∀ U : Ultrafilter V, Escapes U → Uniaxial (remote U ω) := by
  have hl := hw.localState ha.2.1
  have hr (U : Ultrafilter V) : Escapes U → Uniaxial (remote U ω) := hw.axis hg ha hjk
  exact ⟨hl,no_dipole hl hr,fun x a b => no_spin_pair hl hr x _ b,hr⟩


theorem Local.remote_central (h : Local ω) (hu : Escapes U)
    (w v : Word V) (i : Ind) (l : List Ind) :
    Tendsto (fun x => remote U ω (w ++ [(x,i)] ++ v) l) U
      (𝓝 (remote U ω (w ++ v) (i::l))) := by
  have he (l : List Ind) (w v : Word V) (x : V) (hx : x ∉ sites v) :
      remote U ω (w ++ [(x,i)] ++ v) l = remote U ω (w ++ v ++ [(x,i)]) l := by
    induction l generalizing w v with
    | nil => exact h.central hx w i
    | cons j l ih =>
      refine tendsto_nhds_unique ((h.remote_tendsto U _ _ _).congr' ?_) (h.remote_tendsto U _ _ _)
      filter_upwards [hu.ne x] with y hy
      have ht := ih w (v ++ [(y,j)]) (by simp [sites,hy,show x ∉ v.map Prod.fst by simpa [sites] using hx])
      have hz := ih (w ++ v) [(y,j)] (by simp [sites,hy])
      simp only [List.append_assoc] at ht hz ⊢
      exact ht.trans hz.symm
  exact (h.remote_tendsto U (w ++ v) i l).congr'
    ((hu.avoid (sites v)).mono fun x hx => (he l w v x hx).symm)

end Nematic
