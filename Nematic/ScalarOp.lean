module

public import Nematic.Angular
public import Nematic.Ladder

/-!
# Exchange and singlet words are spin scalars
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace Nematic


namespace Angular
open Matrix Stencil

variable {X : Type} [Fintype X] {x y : X} {A : Op X}

theorem anti_herm (h : x ≠ y) : (anti x y)ᴴ = anti x y := by
  simp only [anti,conjTranspose_sum,conjTranspose_mul,unitOp_adj,Prod.swap_prod_mk,unitOp_commute h.symm]
  rw [Finset.sum_comm]

theorem swap_herm (h : x ≠ y) : (swapOp x y)ᴴ = swapOp x y := by
  simp only [swapOp,conjTranspose_sum,conjTranspose_mul,unitOp_adj,Prod.swap_prod_mk,unitOp_commute h.symm]
  rw [Finset.sum_comm]

theorem cross (h : x ≠ y) (a b : C) :
    unitOp x (a,b) * anti x y = unitOp y (bar b,bar a) * anti x y := by
  have hh (i : C) : (bar a = bar i) ↔ a = i := by
    exact (Function.LeftInverse.injective (show Function.LeftInverse bar bar from bar_bar)).eq_iff
  simp only [anti,Finset.mul_sum,← Matrix.mul_assoc,unitOp_commute h.symm (bar b,bar a),
    Matrix.mul_assoc (unitOp x _) (unitOp y (bar b,bar a)),units_mul,ite_mul,mul_ite,
    Matrix.zero_mul,Matrix.mul_zero,hh]
  simp

theorem pair_up (h : x ≠ y) : Commute (up x + up y) (anti x y) := by
  have he : (up x + up y) * anti x y = 0 := by
    simp only [up,Matrix.add_mul,Matrix.sub_mul,cross h,show bar 0 = 2 from rfl,
      show bar 1 = 1 from rfl,show bar 2 = 0 from rfl]
    abel
  have hf : (up x + up y)ᴴ * anti x y = 0 := by
    simp only [up,conjTranspose_add,conjTranspose_sub,unitOp_adj,Prod.swap_prod_mk,Matrix.add_mul,
      Matrix.sub_mul,cross h,show bar 0 = 2 from rfl,
      show bar 1 = 1 from rfl,show bar 2 = 0 from rfl]
    abel
  have hg := congrArg Matrix.conjTranspose hf
  rw [conjTranspose_mul,anti_herm h,conjTranspose_conjTranspose,conjTranspose_zero] at hg
  exact he.trans hg.symm

theorem swap_up (h : x ≠ y) : Commute (up x + up y) (swapOp x y) := by
  have h' (i j : X) (hne : i ≠ j) :
      up i * swapOp i j = swapOp i j * up j := by
    simp only [up,Matrix.sub_mul,move_swap hne,Matrix.mul_sub]
  have hb := h' _ _ h.symm
  rw [swap_symm h] at hb
  show _ * _ = _ * _
  rw [Matrix.add_mul,h' _ _ h,hb,Matrix.mul_add,add_comm]

def atom (p : Link X) : Op X := if p.1 then anti p.2.1 p.2.2 else swapOp p.2.1 p.2.2

def word (w : Chain X) : Op X := (w.map atom).prod

def Valid (w : Chain X) : Prop := ∀ p ∈ w, p.2.1 ≠ p.2.2

theorem transform {U : Op X} (h : Change U) (w : Chain X) :
    act U (Stencil.op w) = word w := by
  induction w with
  | nil => simpa [Stencil.op,word] using h.gate.one
  | cons p w ih =>
    rcases p with ⟨b,x,y⟩
    rw [op_cons,h.gate.act_mul,ih,show word ((b,x,y)::w) = atom (b,x,y) * word w by simp [word]]
    cases b
    · exact congrArg (· * word w) (h.swap x y)
    · exact congrArg (· * word w) (h.pair x y)

theorem atom_star (p : Link X) (h : p.2.1 ≠ p.2.2) : (atom p)ᴴ = atom p := by
  unfold atom
  split
  · exact anti_herm h
  · exact swap_herm h

theorem word_star (w : Chain X) (h : Valid w) : (word w)ᴴ = word w.reverse := by
  induction w with
  | nil => simp [word]
  | cons p w ih =>
    rw [show word (p::w) = atom p * word w by simp [word],conjTranspose_mul,atom_star p
      (h _ List.mem_cons_self),ih (fun a ha => h a (List.mem_cons_of_mem _ ha))]
    simp [word]

theorem atom_up (p : Link X) (hp : p.2.1 ≠ p.2.2) : Commute (raiseOp X) (atom p) := by
  rcases p with ⟨b,x,y⟩
  change x ≠ y at hp
  let D := (Finset.univ.erase x).erase y
  have he : raiseOp X = (∑ z ∈ D, up z) + (up x + up y) := by
    unfold raiseOp D
    rw [← Finset.sum_erase_add _ _ (Finset.mem_univ x),← Finset.sum_erase_add _ _
      (Finset.mem_erase.mpr ⟨hp.symm,Finset.mem_univ y⟩)]
    abel
  rw [he]
  apply Commute.add_left
  · apply Commute.sum_left
    intro z hz
    simp [D] at hz
    have ha (j : Ind) (f : C → C → Ind) :
        Commute (unitOp z j) (∑ i, ∑ k, unitOp x (i,k) * unitOp y (f i k)) := by
      apply Commute.sum_right
      intro i _
      apply Commute.sum_right
      intro k _
      exact Commute.mul_right (unitOp_commute hz.2 _ _) (unitOp_commute hz.1 _ _)
    cases b
    · exact (ha _ (fun i j => (j,i))).sub_left (ha _ _)
    · exact (ha _ (fun i j => (bar i,bar j))).sub_left (ha _ _)
  · cases b
    · exact swap_up hp
    · exact pair_up hp

theorem word_up (w : Chain X) (h : Valid w) : Commute (raiseOp X) (word w) := by
  induction w with
  | nil => exact Commute.one_right _
  | cons p w ih =>
    rw [show word (p::w) = atom p * word w by simp [word]]
    exact (atom_up p (h _ List.mem_cons_self)).mul_right
      (ih fun a ha => h a (List.mem_cons_of_mem _ ha))

end Angular
end Nematic
