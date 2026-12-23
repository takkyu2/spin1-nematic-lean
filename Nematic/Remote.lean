module

public import Nematic.Rotation

/-!
# Joint moments with a common point at infinity
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace Nematic

variable {V : Type} {ω : Table V} {U : Ultrafilter V}

def Escapes (U : Ultrafilter V) := (U : Filter V) ≤ cofinite

theorem Escapes.avoid (h : Escapes U) (s : Finset V) : ∀ᶠ x in U, x ∉ s :=
  h (show ∀ᶠ x in cofinite, x ∉ s from s.finite_toSet.compl_mem_cofinite)

theorem Escapes.ne (h : Escapes U) (x : V) : ∀ᶠ y in U, x ≠ y := by
  filter_upwards [h.avoid {x}] with y hy
  exact Ne.symm (by simpa using hy)

theorem remote_step {ω : Table V} (U : Ultrafilter V)
    (w : Word V) (i : Ind) (l : List Ind)
    (hb : ∀ v, ‖remote U ω v l‖ ≤ 1) :
    Tendsto (fun x => remote U ω (w ++ [(x,i)]) l) U (𝓝 (remote U ω w (i::l))) ∧
    ‖remote U ω w (i::l)‖ ≤ 1 := by
  let f := fun x => remote U ω (w ++ [(x,i)]) l
  have hh : Metric.closedBall (0 : ℂ) 1 ∈ U.map f := by
    change ∀ᶠ x in U, f x ∈ Metric.closedBall (0 : ℂ) 1
    exact Eventually.of_forall fun x => by simpa [f] using hb (w ++ [(x,i)])
  obtain ⟨z,hz,he⟩ := (isCompact_closedBall (0 : ℂ) 1).ultrafilter_le_nhds' _ hh
  have ht : Tendsto f U (𝓝 z) := he
  rw [remote,show limUnder (U : Filter V) f = z from ht.limUnder_eq]
  exact ⟨ht,by simpa using hz⟩

theorem Local.remote_bound (h : Local ω) (U : Ultrafilter V) (w : Word V) (l : List Ind) :
    ‖remote U ω w l‖ ≤ 1 := by
  induction l generalizing w with
  | nil => exact h.bound w
  | cons i l ih => exact (remote_step (ω := ω) U w i l ih).2

theorem Local.remote_tendsto (h : Local ω) (U : Ultrafilter V) (w : Word V) (i : Ind)
    (l : List Ind) :
    Tendsto (fun x => remote U ω (w ++ [(x,i)]) l) U (𝓝 (remote U ω w (i::l))) :=
  (remote_step (ω := ω) U w i l fun v => h.remote_bound U v l).1

theorem Local.central (h : Local ω) {x : V} {v : Word V}
    (hx : x ∉ sites v) (w : Word V) (i : Ind) :
    ω (w ++ [(x,i)] ++ v) = ω (w ++ v ++ [(x,i)]) := by
  let F := insert x (sites w ∪ sites v)
  obtain ⟨a,ha⟩ := local_word (show sites w ⊆ F by simp [F]; grind)
  obtain ⟨b,hb⟩ := local_word (show sites v ⊆ F by simp [F]; grind)
  let y : F := ⟨x,by simp [F]⟩
  have hy : y ∉ sites b := by
    intro hm
    apply hx
    rw [← hb,sites_relabel]
    exact Finset.mem_image_of_mem _ hm
  have hr : Rep (fun u => ω (relabel (inPatch F) u)) := ensemble_family (h _ (inPatch F))
  have he : wordOp (a ++ [(y,i)] ++ b) = wordOp (a ++ b ++ [(y,i)]) := by
    simp only [wordOp_append,wordOp_cons,wordOp_nil,mul_one,mul_assoc,(unitOp_word i hy).eq]
  have hu := (hr.word (a ++ [(y,i)] ++ b)).symm.trans
    ((congrArg _ he).trans (hr.word (a ++ b ++ [(y,i)])))
  simpa only [relabel_append,relabel_cons,relabel_nil,show inPatch F y = x from rfl,ha,hb] using hu

theorem Local.trace (h : Local ω) (x : V) (w : Word V) :
    ∑ a : C, ω (w ++ [(x,a,a)]) = ω w := by
  let F := insert x (sites w)
  obtain ⟨a,ha⟩ := local_word (show sites w ⊆ F from Finset.subset_insert _ _)
  let y : F := ⟨x,by simp [F]⟩
  let m := fun u => ω (relabel (inPatch F) u)
  have hr : Rep m := ensemble_family (h _ (inPatch F))
  have he : ∑ c : C, m (a ++ [(y,c,c)]) = m a := by
    simp only [← hr.word,wordOp_append,wordOp_cons,wordOp_nil,mul_one,← moment_sum,
      ← Finset.mul_sum,units_sum]
  simpa only [m,relabel_append,relabel_cons,relabel_nil,show inPatch F y = x from rfl,ha] using he

theorem Local.remote_trace (h : Local ω) (U : Ultrafilter V) (w : Word V) (l : List Ind) :
    ∑ a : C, remote U ω w (l ++ [(a,a)]) = remote U ω w l := by
  induction l generalizing w with
  | nil =>
    exact tendsto_nhds_unique (tendsto_finsetSum _ fun a _ => h.remote_tendsto U w (a,a) [])
      (by simpa only [remote,h.trace] using
        (tendsto_const_nhds (x := ω w) (f := (U : Filter V))))
  | cons i l ih =>
    exact tendsto_nhds_unique
      (tendsto_finsetSum _ fun a _ => h.remote_tendsto U w i (l ++ [(a,a)]))
      (by simp only [ih]; exact h.remote_tendsto U w i l)

end Nematic
