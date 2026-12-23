module

public import Nematic.Push

/-!
# Passing locality and all rotated signs to closed convex hulls
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace Nematic


variable {V : Type} {ω : Table V} {U : Ultrafilter V} {G : SimpleGraph V}
  {B : ℕ → Box V} {m : Samples B} {J K : ℝ}

def Signed (ω : Table V) : Prop :=
  Local ω ∧ ∀ R : RMat, Frame R →
    (∀ x y : V, x ≠ y → ∀ a b : C, 0 ≤ (turn R ω [(x,a,b),(y,a,b)]).re) ∧
    ∀ x y z : V, x ≠ y → y ≠ z → x ≠ z → ∀ a b c : C,
      0 ≤ (turn R ω [(x,a,b),(y,b,c),(z,c,a)]).re

theorem Normal.localState (h : Normal m)
    (hi : ∀ x y, ∀ᶠ n in atTop, (B n).p x = (B n).p y → x = y)
    (hw : Tendsto (fun n w => m n (relabel (B n).p w)) atTop (𝓝 ω)) : Local ω := by
  intro X _ f
  apply isClosed_closedConvexHull.mem_of_tendsto ((continuous_relabel f).continuousAt.tendsto.comp hw)
  have hf : ∀ᶠ n in atTop, ∀ i j, (B n).p (f i) = (B n).p (f j) → f i = f j :=
    eventually_all.mpr fun i => eventually_all.mpr fun j => hi _ _
  filter_upwards [hf] with n hn
  let g : X ↪ (B n).X := ⟨(B n).p ∘ f,fun i j e => f.injective (hn i j e)⟩
  have hr := Rep.restrict (h.rep n) g
  simp only [Function.comp_apply,relabel_comp]
  exact hr.normal (ensemble_empty (h n))

theorem Near.signed (h : Near J K B m) (hjk : Interior J K) (hg : G.Connected)
    (ha : Approximates G B) (hw : Tendsto (fun n w => m n (relabel (B n).p w)) atTop (𝓝 ω)) :
    Signed ω := by
  refine ⟨h.1.localState ha.2.1 hw,?_⟩
  intro R hr
  have ht := h.turns hr
  have hd := ht.aligned hjk ha
  have hc : Tendsto (fun n w => turn R (m n) (relabel (B n).p w)) atTop (𝓝 (turn R ω)) := by
    simp only [turn_map]
    exact tendsto_pi_nhds.mpr fun w => (continuous_turn R w).continuousAt.tendsto.comp hw
  exact ⟨fun _ _ e a b => ht.sign hc _ (hd.pair hg e a b),
    fun _ _ _ e f g a b c => ht.sign hc _ (hd.cycle hg e f g a b c)⟩

theorem Local.turns (h : Local ω) {R : RMat} (hr : Frame R) : Local (turn R ω) := by
  intro X _ f
  simp only [turn_map]
  exact turn_normal hr (h _ _)

theorem Local.diag (h : Local ω) (x : V) (a : C) : 0 ≤ (ω [(x,a,a)]).re := by
  let f : Unit ↪ V := ⟨fun _ => x,fun _ _ _ => rfl⟩
  have hr : Rep (fun w => ω (relabel f w)) := ensemble_family (h Unit f)
  have he := hr.square (unitOp () (a,a))
  rw [unitOp_adj,Prod.swap_prod_mk,units_mul,ite_eq_left rfl] at he
  simpa only [show unitOp () (a,a) = wordOp [((),a,a)] by simp,hr.word,relabel_cons,relabel_nil,show f () = x from rfl] using he

def slab (U : Ultrafilter V) (S : Set (Table V)) := closedConvexHull ℝ (remote U '' S)

variable {M : Joint V} {S : Set (Table V)}

theorem slab_induction (h : M ∈ slab U S)
    (P : Joint V → Prop) (hc : IsClosed {x | P x})
    (hadd : ∀ x, P x → ∀ y, P y → ∀ a b : ℝ, 0 ≤ a → 0 ≤ b → a + b = 1 →
      P (a • x + b • y))
    (hp : ∀ ω ∈ S, P (remote U ω)) : P M := by
  refine (closedConvexHull_min (t := {x | P x}) ?_ ?_ hc) h
  · rintro _ ⟨ψ,hψ,rfl⟩
    exact hp _ hψ
  · exact fun _ hx _ hy _ _ ha hb hab => hadd _ hx _ hy _ _ ha hb hab

theorem slab_local (hs : ∀ η ∈ S, Local η) (h : M ∈ slab U S) :
    Local (fun w => M w []) := by
  exact slab_induction h (fun N => Local (fun w => N w []))
    (local_closed.preimage (show Continuous (fun N : Joint V => fun w => N w []) by fun_prop))
    (fun x hx y hy _ _ ha hb hab => local_convex (x := fun w => x w []) (y := fun w => y w []) hx hy ha hb hab) (fun η hη => hs η hη)

theorem slab_unit (hs : ∀ η ∈ S, Local η) (h : M ∈ slab U S) : M [] [] = 1 :=
  (slab_local hs h).unit

theorem slab_trace (hs : ∀ η ∈ S, Local η) (h : M ∈ slab U S) : push 1 M = M := by
  refine slab_induction h (fun N => push 1 N = N)
    (isClosed_eq (push 1).continuous continuous_id) ?_ (fun η hn => push_unit (hs η hn) _)
  intro x hx y hy a b _ _ _
  simp only [map_add,map_smul,hx,hy]

theorem slab_adj (hs : ∀ η ∈ S, Local η) (h : M ∈ slab U S) (i : Ind) :
    M [] [i.swap] = conj (M [] [i]) := by
  refine slab_induction h (fun N => N [] [i.swap] = conj (N [] [i]))
    (isClosed_eq (by fun_prop) (by fun_prop)) ?_ ?_
  · intro x hx y hy a b _ _ _
    simp [hx,hy]
  intro η hn
  apply tendsto_nhds_unique ((hs η hn).remote_tendsto U [] i.swap [])
  have hc := Complex.continuous_conj.continuousAt.tendsto.comp
    ((hs η hn).remote_tendsto U [] i [])
  exact hc.congr fun x => ((hs η hn).conj [(x,i)]).symm

theorem slab_bound (hs : ∀ η ∈ S, Local η) (h : M ∈ slab U S)
    (w : Word V) (l : List Ind) : ‖M w l‖ ≤ 1 := by
  refine slab_induction h (fun N => ‖N w l‖ ≤ 1) (isClosed_le (by fun_prop) continuous_const)
    ?_ (fun η hn => (hs η hn).remote_bound _ _ _)
  intro x hx y hy a b ha hb hab
  change ‖a • x w l + b • y w l‖ ≤ 1
  apply (norm_add_le _ _).trans
  rw [norm_smul,norm_smul,Real.norm_eq_abs,Real.norm_eq_abs,abs_of_nonneg ha,abs_of_nonneg hb]
  nlinarith

theorem slab_compact (hs : ∀ η ∈ S, Local η) (U : Ultrafilter V) : IsCompact (slab U S) := by
  apply (isCompact_univ_pi (fun _ : Word V => isCompact_univ_pi
    (fun _ : List Ind => isCompact_closedBall (0 : ℂ) 1))).of_isClosed_subset
      isClosed_closedConvexHull
  intro M h w _ l _
  simpa using slab_bound hs h w l

theorem slab_nonneg (h : M ∈ slab U S) (f : Joint V →L[ℝ] Joint V)
    (hf : ∀ η ∈ S, 0 ≤ (f (remote U η) [] []).re) : 0 ≤ (f M [] []).re := by
  refine slab_induction h (fun N => 0 ≤ (f N [] []).re)
    (isClosed_le continuous_const (by fun_prop)) ?_ hf
  intro x hx y hy a b ha hb _
  simp only [map_add,map_smul,Pi.add_apply,Pi.smul_apply,Complex.add_re,Complex.real_smul,
    Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero]
  exact add_nonneg (mul_nonneg ha hx) (mul_nonneg hb hy)

theorem slab_diag (hs : ∀ η ∈ S, Local η) (h : M ∈ slab U S)
    {R : RMat} (hr : Frame R) (a : C) : 0 ≤ (push (blade R (a,a)) M [] []).re := by
  apply slab_nonneg h
  intro η hn
  refine ge_of_tendsto (Complex.continuous_re.continuousAt.tendsto.comp
    ((hs η hn).push_limit U [] (blade R (a,a)))) ?_
  exact Eventually.of_forall fun x => ((hs η hn).turns hr).diag x a

theorem slab_pair (hs : ∀ η ∈ S, Signed η) (h : M ∈ slab U S) (hu : Escapes U)
    {R : RMat} (hr : Frame R) (a b : C) :
    0 ≤ (push (blade R (a,b)) (push (blade R (a,b)) M) [] []).re := by
  refine slab_nonneg h ((push _).comp (push _)) ?_
  intro η hn
  exact (hs η hn).1.push_pair hu _ _ fun x y hxy => ((hs η hn).2 R hr).1 x y hxy a b

theorem slab_cycle (hs : ∀ η ∈ S, Signed η) (h : M ∈ slab U S) (hu : Escapes U)
    {R : RMat} (hr : Frame R) (a b c : C) :
    0 ≤ (push (blade R (a,b)) (push (blade R (b,c)) (push (blade R (c,a)) M)) [] []).re := by
  refine slab_nonneg h ((push _).comp ((push _).comp (push _))) ?_
  intro η hn
  exact (hs η hn).1.push_triple hu _ _ _ fun x y z e f g =>
    ((hs η hn).2 R hr).2 x y z e f g a b c

end Nematic
