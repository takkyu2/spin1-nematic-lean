module

public import Nematic.Selected
public import Nematic.Deficit

/-!
# Rotating local tests and translating selections
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace Nematic


variable {X : Type} {J K : ℝ} {ω η : State} {R : RMat} {T : State → State}

theorem turn_add (R : RMat) (m n : Table X) :
    turn R (m+n) = turn R m + turn R n := by
  funext w
  induction w generalizing m n with
  | nil => rfl
  | cons p w ih =>
    rcases p with ⟨x,a⟩
    have he (i) := ih (fun v => m ((x,i)::v)) (fun v => n ((x,i)::v))
    simp only [Pi.add_def] at he
    simp only [Pi.add_apply,turn,he,mul_add,Finset.sum_add_distrib]

theorem turn_scale (R : RMat) (a : ℝ) (m : Table X) : turn R (a • m) = a • turn R m := by
  funext w
  induction w generalizing m with
  | nil => rfl
  | cons p w ih =>
    rcases p with ⟨x,b⟩
    have he (i) := ih (fun v => m ((x,i)::v))
    simp only [Pi.smul_def] at he
    simp only [Pi.smul_apply,turn,he,mul_smul_comm,Finset.smul_sum]

def slide (z : Cell) (ω : State) : State := fun w => ω (relabel (z+·) w)

theorem Valid.slide (h : Valid ω) (z : Cell) : Valid (Nematic.slide z ω) := by
  intro X _ f
  simp only [Nematic.slide,relabel_comp]
  exact h _ (f.trans (Equiv.addLeft z).toEmbedding)

theorem slide_back (z : Cell) (ω : State) : slide (-z) (slide z ω) = ω := by
  funext w
  simp [slide,Function.comp_def,relabel]

def translated (T : State → State) (z : Cell) : State → State :=
  fun ω => slide (-z) (T (slide z ω))

theorem Selector.translate (h : Selector T) (z : Cell) : Selector (translated T z) := by
  refine ⟨fun hx => (h.pos (hx.slide z)).slide (-z),?_,?_⟩
  · intro x hx
    have he := (h.rem (hx.slide z)).slide (-z)
    change Valid (slide (-z) (slide z x) - translated T z x) at he
    rwa [slide_back] at he
  intro x y hx hy
  change slide (-z) (T (slide z x + slide z y)) = _
  rw [h.add (hx.slide _) (hy.slide _)]
  rfl

theorem TI.translated_value (h : TI ω) {t : ℝ} (ht : T ω = t • η) (z : Cell) :
    translated T z ω = t • slide (-z) η := by
  rw [translated,show slide z ω = ω from funext (h.2 z),ht]
  rfl

theorem deficit_add (J K : ℝ) (L : ℕ) : AdditiveOnStates (deficit J K L) := by
  intro x y _ _
  have he : restrictBox L (x+y) = restrictBox L x + restrictBox L y := rfl
  simp only [deficit,Pi.add_apply,Complex.add_re,he,score_add]
  ring

theorem deficit_scale (J K : ℝ) (L : ℕ) (t : ℝ) (ω : State) :
    deficit J K L (t • ω) = t * deficit J K L ω := by
  have he : restrictBox L (t • ω) = t • restrictBox L ω := rfl
  simp only [deficit,Pi.smul_apply,Complex.smul_re,smul_eq_mul,he,score_scale]
  ring

def shiftedTest (R : RMat) (z : Cell) (w : Word Cell) (δ k : ℝ) (ω : State) :=
  k * (δ * (ω []).re + (turn R ω (relabel (z+·) w)).re)

theorem test_add (R : RMat) (z : Cell) (w : Word Cell) (δ k : ℝ) :
    AdditiveOnStates (shiftedTest R z w δ k) := by
  intro x y _ _
  simp only [shiftedTest,turn_add,Pi.add_apply,Complex.add_re]
  ring

theorem test_scale (R : RMat) (z : Cell) (w : Word Cell) (δ k t : ℝ) (ω : State) :
    shiftedTest R z w δ k (t • ω) = t * shiftedTest R z w δ k ω := by
  simp only [shiftedTest,turn_scale,Pi.smul_apply,Complex.smul_re,smul_eq_mul]
  ring

theorem test_slide (R : RMat) (z : Cell) (w : Word Cell) (δ k : ℝ) (h : Local η) :
    shiftedTest R z w δ k (slide (-z) η) = k * (δ + (turn R η w).re) := by
  have he : (fun u => slide (-z) η (relabel (z+·) u)) = η := by
    change slide z (slide (-z) η) = η
    simpa using slide_back (-z) η
  rw [shiftedTest,turn_map,he,show slide (-z) η [] = η [] from rfl,h.unit,Complex.one_re,mul_one]

theorem relabel_agree {Y : Type} {f g : X → Y} {w : Word X}
    (h : ∀ x ∈ sites w, f x = g x) : relabel f w = relabel g w := by
  apply List.map_congr_left
  intro i hi
  exact Prod.ext (h _ (mem_sites hi)) rfl

theorem packed_read {r n : ℕ} (i : Site n) (R : RMat) (ω : State) {w : Word Cell}
    (hr : ∀ x ∈ sites w, Inside r x) :
    turn R (restrictBox (packedL r n) ω) (relabel (locate r i) w) =
      turn R ω (relabel (origin r i+·) w) := by
  have ht (v) : turn R (restrictBox (packedL r n) ω) v =
      turn R ω (relabel (liftSite (packedL r n)) v) := (turn_map _ _ _ _).symm
  rw [ht,relabel_comp,Function.comp_def,relabel_agree (g := (origin r i+·)) (fun x hx => lift_locate _ (hr x hx))]

end Nematic
