module

public import Nematic.TileFrame

/-!
# Commuting involutions of the averaged spin operator
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace Nematic


namespace Tile
open Matrix Angular

variable {n : ℕ}

abbrev Motion (n : ℕ) := Equiv.Perm (Config (Fin n))
def Axis.motion (a : Axis n) : Motion n := shuffle a.perm (Equiv.refl C)
def invert (n : ℕ) : Motion n := shuffle (Equiv.refl _) spinFlip

theorem Axis.motion_apply (a : Axis n) (σ : Config (Fin n)) (i : Fin n) :
    a.motion σ i = σ (a.map i) := rfl

theorem Axis.turn (a : Axis n) : Function.Involutive a.motion := by
  intro σ
  funext i
  simp only [motion_apply,a.inv]

theorem invert_turn : Function.Involutive (invert n) := fun σ => funext fun i => bar_bar (σ i)

theorem Axis.level_unchanged (a : Axis n) (σ : Config (Fin n)) :
    level (a.motion σ) = level σ := Equiv.sum_comp a.perm fun i => ((σ i).val - 1 : ℤ)

theorem inverted_level (σ : Config (Fin n)) : level (invert n σ) = - level σ := by
  rw [level,level,← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  change ((bar (σ i)).val - 1 : ℤ) = _
  unfold bar
  dsimp only
  omega

def Fixed (e : Motion n) (A : Op (Fin n)) := A.submatrix e e = A

theorem Fixed.add {e : Motion n} {A B : Op (Fin n)} (hA : Fixed e A) (hB : Fixed e B) :
    Fixed e (A+B) := by rw [Fixed,sub_add,hA,hB]

theorem Fixed.shift {e : Motion n} {A : Op (Fin n)} (hA : Fixed e A) (s : ℤ) :
    Fixed e (A+(s:ℂ) • (1 : Op (Fin n))) := by
  apply hA.add
  rw [Fixed,sub_scale,submatrix_one_equiv]

theorem inversion (l : Deck n) : Fixed (invert n) (operator l) := by
  have he : transport (Equiv.refl _) l = l := by
    simp [transport]
  rw [Fixed,invert,shuffled spinFlip _ (fun _ => rfl),he]

namespace Frame
variable (F : Frame n) (l : Deck n)

theorem doubled (a : Axis n) :
    operator (double a l) = operator l + (operator l).submatrix a.motion a.motion := by
  rw [double,append_op,Axis.motion,shuffled _ _ (fun _ => rfl)]

theorem fix_double (a : Axis n) : Fixed a.motion (operator (double a l)) := by
  rw [doubled,Fixed,sub_add,add_comm]
  congr 1
  ext σ τ
  simp only [submatrix_apply,a.turn σ,a.turn τ]

theorem fix_y : Fixed F.y.motion (operator (F.build l)) := fix_double _ _

theorem commute (σ : Config (Fin n)) : F.y.motion (F.x.motion σ) = F.x.motion (F.y.motion σ) :=
  funext fun i => congrArg σ (F.comm i).symm

theorem fix_x : Fixed F.x.motion (operator (F.build l)) := by
  let r := choose F.useZ F.z l
  have h : Fixed F.x.motion (operator (choose F.useX F.x r)) := by
    cases hx : F.useX
    · have he : F.x.motion = Equiv.refl _ := by
        apply Equiv.ext; intro σ; funext i
        exact congrArg σ (F.neutral hx i)
      rw [he]; rfl
    · exact fix_double _ _
  rw [build,doubled]
  apply h.add
  unfold Fixed
  let A := operator (choose F.useX F.x r)
  change (A.submatrix F.y.motion F.y.motion).submatrix F.x.motion F.x.motion =
    A.submatrix F.y.motion F.y.motion
  have he : A.submatrix F.x.motion F.x.motion = A := h
  ext σ τ
  simp only [submatrix_apply,commute]
  exact congrArg (fun M : Op (Fin n) => M (F.y.motion σ) (F.y.motion τ)) he

end Frame
end Tile
end Nematic
