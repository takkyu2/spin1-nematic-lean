module

public import Nematic.Gaussian

/-!
# Two-outcome local measurements and their conditional fields
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace Nematic


open Matrix

variable {X Y Z : Type}

def reward (J K : ℝ) (m : Table X) (A : Mat) (v : X → ℝ) (x y : X) :=
  gain J K m x y + K * offset m A v x y

def income (J K : ℝ) (E : Bonds X) (m : Table X) (A : Mat) (v : X → ℝ) :=
  ∑ e ∈ E, reward J K m A v e.1 e.2

theorem income_eq (J K : ℝ) (E : Bonds X) (m : Table X) (A : Mat) (v : X → ℝ) :
    income J K E m A v = score J K E m + K * fieldPay E m A v := by
  simp only [income,reward,score,fieldPay,Finset.sum_add_distrib,Finset.mul_sum]

theorem income_zero (J K : ℝ) (E : Bonds X) (m : Table X) (A : Mat) :
    income J K E m A 0 = score J K E m := by simp [income,reward,offset,score]

theorem income_add (J K : ℝ) (E : Bonds X) (m n : Table X) (A : Mat) (v : X → ℝ) :
    income J K E (m+n) A v = income J K E m A v + income J K E n A v := by
  rw [income_eq,income_eq,income_eq,score_add,fieldPay_add]
  ring

theorem reward_pull (J K : ℝ) (f : X ↪ Y) (m : Table Y) (A : Mat) (v : Y → ℝ) (x y : X) :
    reward J K m A v (f x) (f y) = reward J K (pull f m) A (v ∘ f) x y := rfl

theorem reward_add (J K : ℝ) (m n : Table X) (A : Mat) (v : X → ℝ) (x y : X) :
    reward J K (m+n) A v x y = reward J K m A v x y + reward J K n A v x y := by
  simpa only [income,Finset.sum_singleton] using income_add J K {(x,y)} m n A v

theorem post_add (m n : Table X) [Fintype X] (A : Op X) :
    post (m+n) A = post m A + post n A := by
  funext w
  simp [post,moment,mul_add,Finset.sum_add_distrib]

structure Instrument (X : Type) [Fintype X] where
  k : Bool → Op X
  v : Bool → X → ℝ
  complete : (k true)ᴴ * k true + (k false)ᴴ * k false = 1

namespace Instrument
variable [Fintype X] [Fintype Y] (D : Instrument X)

def profit (J K : ℝ) (E : Bonds X) (m : Table X) (A : Mat) :=
  income J K E (post m (D.k true)) A (D.v true) +
    income J K E (post m (D.k false)) A (D.v false) - score J K E m

theorem profit_add (J K : ℝ) (E : Bonds X) (m n : Table X) (A : Mat) :
    D.profit J K E (m+n) A = D.profit J K E m A + D.profit J K E n A := by
  simp only [profit,post_add,income_add,score_add]
  ring

def lift (f : X ↪ Y) : Instrument Y where
  k b := extendOp f (D.k b)
  v b := Function.extend f (D.v b) 0
  complete := by rw [← extend_adj,← extend_adj,← extend_mul,← extend_mul,← extend_add,D.complete,extend_one]

theorem lift_v (f : X ↪ Y) (b : Bool) (x : X) : (D.lift f).v b (f x) = D.v b x :=
  f.injective.extend_apply _ _ _

theorem lift_v_out (f : X ↪ Y) (b : Bool) (y : Y) (h : ∀ x, f x ≠ y) :
    (D.lift f).v b y = 0 := by
  change Function.extend f (D.v b) 0 y = 0
  rw [Function.extend_apply' _ _ _ (by simpa using h)]
  rfl

theorem lift_post (f : X ↪ Y) {m : Table Y} (h : Rep m) (b : Bool) :
    pull f (post m ((D.lift f).k b)) = post (pull f m) (D.k b) := by
  funext w
  simp only [pull,post,act,lift,← extend_word,← extend_adj,← extend_mul,h.embedded]
  rfl

def mix (m : Table X) := post m (D.k true) + post m (D.k false)

theorem fixed {m : Table X} (h : Rep m) (w : Word X)
    (hw : ∀ b, Commute (D.k b) (wordOp w)) : D.mix m w = m w := by
  simp only [mix,Pi.add_apply,post,act,Matrix.mul_assoc,← (hw _).eq]
  rw [← Matrix.mul_assoc,← Matrix.mul_assoc,← moment_add,← Matrix.add_mul,D.complete,one_mul,h.word]

theorem weight {m : Table X} (h : Rep m) :
    post m (D.k true) [] + post m (D.k false) [] = m [] :=
  D.fixed h [] fun _ => Commute.one_right _

theorem separate (f : X ↪ Y) (g : Z ↪ Y) (hg : ∀ i j, f i ≠ g j)
    {m : Table Y} (h : Rep m) :
    pull g ((D.lift f).mix m) = pull g m := by
  funext w
  refine (D.lift f).fixed h _ fun b => extend_commutes _ _ _ ?_
  intro i hi
  simp [sites,relabel] at hi
  grind

end Instrument
end Nematic
