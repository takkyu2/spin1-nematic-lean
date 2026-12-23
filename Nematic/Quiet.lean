module

public import Nematic.Instrument

/-!
# Locality of the change in energy including an outcome-dependent field
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace Nematic


namespace Instrument
variable {X Y : Type} [Fintype X] [Fintype Y] {D : Instrument X}
  {m : Table X} {J K : ℝ} {A : Mat} {v : X → ℝ}

def Quiet (D : Instrument X) (x : X) :=
  ∀ b, D.v b x = 0 ∧ ∀ a, Commute (D.k b) (unitOp x a)

theorem quiet_out (D : Instrument X) (f : X ↪ Y) (y : Y) (h : ∀ x, f x ≠ y) :
    (D.lift f).Quiet y := by
  refine fun b => ⟨D.lift_v_out f b y h,fun a => ?_⟩
  simpa only [lift,wordOp,List.map_cons,List.map_nil,List.prod_cons,List.prod_nil,mul_one] using
    extend_commutes f (D.k b) [(y,a)] (fun i => by simp [sites,h i])

theorem quiet_in (f : X ↪ Y) {x : X} (hx : D.Quiet x) : (D.lift f).Quiet (f x) := by
  refine fun b => ⟨by rw [lift_v,(hx b).1],fun a => ?_⟩
  have he : extendOp f (unitOp x a) = unitOp (f x) a := by
    simpa [wordOp,relabel] using extend_word f [(x,a)]
  rw [← he]
  show extendOp f (D.k b) * _ = _ * extendOp f (D.k b)
  rw [← extend_mul,← extend_mul,((hx b).2 a).eq]

def branch (D : Instrument X) (J K : ℝ) (m : Table X) (A : Mat) (v : X → ℝ) (x y : X) :=
  reward J K (post m (D.k true)) A (v + D.v true) x y +
  reward J K (post m (D.k false)) A (v + D.v false) x y - reward J K m A v x y

theorem quiet_branch (hm : Rep m) {x y : X} (hx : D.Quiet x) (hy : D.Quiet y) :
    D.branch J K m A v x y = 0 := by
  have h1 (a) : D.mix m [(x,a)] = m [(x,a)] := D.fixed hm _ fun b => by
    simpa [wordOp] using (hx b).2 a
  have h2 (a) : D.mix m [(y,a)] = m [(y,a)] := D.fixed hm _ fun b => by
    simpa [wordOp] using (hy b).2 a
  have h3 (a c) : D.mix m [(x,a),(y,c)] = m [(x,a),(y,c)] := D.fixed hm _ fun b => by
    simpa [wordOp] using ((hx b).2 a).mul_right ((hy b).2 c)
  have h4 : D.mix m [] = m [] := D.weight hm
  have he (b : Bool) : reward J K (post m (D.k b)) A (v + D.v b) x y =
      reward J K (post m (D.k b)) A v x y := by
    simp only [reward,offset,Pi.add_apply,(hx b).1,(hy b).1,add_zero]
  rw [branch,he,he,← reward_add]
  change reward J K (D.mix m) A v x y - _ = 0
  simp only [reward,offset,gain,mSite,h1,h2,h3,h4,sub_self]

def send (f : X ↪ Y) : (X × X) ↪ (Y × Y) :=
  ⟨fun e => (f e.1,f e.2),fun _ _ h => Prod.ext
    (f.injective (congrArg Prod.fst h)) (f.injective (congrArg Prod.snd h))⟩

structure Fits (D : Instrument X) (F : Bonds X) (E : Bonds Y) (f : X ↪ Y) : Prop where
  sub : F.map (send f) ⊆ E
  away : ∀ e ∈ E, e ∉ F.map (send f) → (D.lift f).Quiet e.1 ∧ (D.lift f).Quiet e.2

theorem Fits.charge {F : Bonds X} {E : Bonds Y} {f : X ↪ Y} (hd : D.Fits F E f)
    {n : Table Y} (hn : Rep n) (J K : ℝ) (A : Mat) {w : Y → ℝ} (hw : ∀ i, w (f i) = 0) :
    income J K E (post n ((D.lift f).k true)) A (w + (D.lift f).v true) +
    income J K E (post n ((D.lift f).k false)) A (w + (D.lift f).v false) -
    income J K E n A w = D.profit J K F (pull f n) A := by
  let d := D.lift f
  let R := fun e : Y × Y => d.branch J K n A w e.1 e.2
  rw [income,income,income,← Finset.sum_add_distrib,← Finset.sum_sub_distrib]
  change (∑ e ∈ E, R e) = _
  rw [← Finset.sum_subset hd.sub (f := R) (fun e he h => quiet_branch hn
    (hd.away e he h).1 (hd.away e he h).2),Finset.sum_map]
  have he (b) : (w + (D.lift f).v b) ∘ f = D.v b := by funext i; simp [hw,lift_v]
  have hz : w ∘ f = 0 := funext hw
  change (∑ e ∈ F, (D.lift f).branch J K n A w (f e.1) (f e.2)) = _
  rw [profit,← income_zero J K F (pull f n) A]
  simp only [branch,reward_pull,lift_post D f hn,he,hz,Finset.sum_add_distrib,
    Finset.sum_sub_distrib,income]

end Instrument
end Nematic
