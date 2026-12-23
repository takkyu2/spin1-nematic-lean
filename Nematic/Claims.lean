module

public import Nematic.SpectrumExists
public import Mathlib.Topology.Ultrafilter

/-!
# Arbitrary cluster points on two-sided local tests
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace Nematic


variable {V : Type} {ω : Table V} {U : Ultrafilter V}

theorem product_of_scalar (h : Local ω) {r : Ind → ℂ}
    (hr : ∀ w i, remote U ω w [i] = ω w * r i) :
    ProductForm (remote U ω) := by
  have ht : (fun i => remote U ω [] [i]) = r := funext fun i => by rw [hr,h.unit,one_mul]
  intro w l
  rw [ht]
  change remote U ω w l = ω w * (l.map r).prod
  induction l generalizing w with
  | nil => simp [remote]
  | cons i l ih =>
    have hc : Tendsto (fun x => ω (w ++ [(x,i)])) U (𝓝 (remote U ω w [i])) :=
      h.remote_tendsto U w i []
    have hh : Tendsto (fun x => remote U ω (w ++ [(x,i)]) l) U
        (𝓝 (remote U ω w [i] * (l.map r).prod)) :=
      (hc.mul_const _).congr' (Eventually.of_forall fun x => (ih _).symm)
    rw [tendsto_nhds_unique (h.remote_tendsto U w i l) hh,hr,mul_assoc]
    rfl

theorem weak_axes [Infinite V] (h : Signed ω) (ha : ∀ U : Ultrafilter V, Escapes U → Uniaxial (remote U ω)) :
    WeakAxes ω := by
  constructor
  · obtain ⟨U,hu⟩ := Ultrafilter.exists_le (cofinite : Filter V)
    refine ⟨fun w i v => remote U ω (w ++ v) [i],mapClusterPt_iff_ultrafilter.mpr ⟨U,hu,?_⟩⟩
    exact tendsto_pi_nhds.mpr fun w => tendsto_pi_nhds.mpr fun i =>
      tendsto_pi_nhds.mpr fun v => h.1.remote_central hu w v i []
  intro R hR
  obtain ⟨U,hu,ht⟩ := mapClusterPt_iff_ultrafilter.mp hR
  have he (w i v) : R w i v = remote U ω (w ++ v) [i] := by
    have hl := tendsto_pi_nhds.mp (tendsto_pi_nhds.mp (tendsto_pi_nhds.mp ht w) i) v
    exact tendsto_nhds_unique hl (h.1.remote_central hu w v i [])
  refine ⟨⟨U,hu,ha U hu,(ha U hu).spectrum h.1 hu,he⟩,?_⟩
  intro r hr
  have hh (w i) : remote U ω w [i] = ω w * r i := by
    simpa only [List.append_nil] using (he w i []).symm.trans (hr w i [])
  have hm : remote U ω ∈ slab U {ω} :=
    subset_closedConvexHull (s := remote U '' {ω}) ⟨ω,rfl,rfl⟩
  have hs : ∀ η ∈ ({ω} : Set (Table V)), Signed η := by simpa using h
  obtain ⟨p,n,hp,hn,hm⟩ := (oriented_center hs hm hu (product_of_scalar h.1 hh)).axis_form
  refine ⟨p,n,hp,hn,funext fun i => ?_⟩
  have hx : remote U ω [] [i] = axis p n i := hm i
  rwa [hh,h.1.unit,one_mul] at hx

end Nematic
