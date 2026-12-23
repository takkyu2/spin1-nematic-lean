module

public import Nematic.Budget
public import Nematic.Bragg
public import Nematic.Cost

/-!
# Averaging a state with its reflection preserves the Bragg intensity
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace Nematic


namespace PointGroup

variable {ω ν : State} {J K : ℝ} {f : Cell → Cell}

def reflect (f : Cell → Cell) (ω : State) : State := fun w => ω (relabel f w)
def mix (ω ν : State) : State := (1/2:ℝ) • ω + (1/2:ℝ) • ν

theorem reflect_twice (hi : Function.Involutive f) (ω : State) :
    reflect f (reflect f ω) = ω := by
  ext w
  simp [reflect,relabel_comp,hi.comp_self]

theorem reflect_mem (h : TI ω) (hi : Function.Involutive f)
    (ha : ∀ x y, f (x+y) = f x + f y) : TI (reflect f ω) := by
  refine ⟨h.1.restrict ⟨f,hi.injective⟩,fun x w => ?_⟩
  unfold reflect
  rw [relabel_comp,show f ∘ (x+·) = (f x+·) ∘ f from funext (ha x),
    ← relabel_comp,h.2]

theorem reflect_window (hi : Function.Involutive f) (ω : State) (F : Finset Cell) :
    window (reflect f ω) F = window ω (F.map ⟨f,hi.injective⟩) := by
  simp only [window,Finset.sum_map,Finset.card_map]
  rfl

theorem reflect_intensity (hi : Function.Involutive f) (h : Local ω) :
    bragg (reflect f ω) = bragg ω := by
  have he {η : State} (ht : Local η) : bragg η ≤ bragg (reflect f η) := by
    refine le_csInf ⟨_,square 0,square_nonempty 0,rfl⟩ ?_
    rintro _ ⟨F,hF,rfl⟩
    rw [reflect_window hi]
    exact bragg_le ht hF.map
  have hh := he (η := reflect f ω) (h.restrict ⟨f,hi.injective⟩)
  rw [reflect_twice hi] at hh
  exact le_antisymm hh (he h)

theorem mix_ti (h : TI ω) (k : TI ν) : TI (mix ω ν) := by
  refine ⟨local_convex (show ω ∈ {μ : State | Local μ} from h.1) k.1
    (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num),?_⟩
  intro x w
  simp only [mix,Pi.add_apply,Pi.smul_apply,h.2,k.2]

theorem mix_two (ω ν : State) (x y : Cell) (A B : Mat) :
    two (mix ω ν) x y A B = (1/2:ℝ) • two ω x y A B + (1/2:ℝ) • two ν x y A B := by
  simp only [mix,two,Pi.add_apply,Pi.smul_apply,mul_add,mul_smul_comm,
    Finset.sum_add_distrib,← Finset.smul_sum]

theorem mix_window (ω ν : State) (F : Finset Cell) :
    window (mix ω ν) F = (1/2) * window ω F + (1/2) * window ν F := by
  simp only [window,tensor,mix_two,Complex.add_re,Complex.smul_re,smul_eq_mul,
    Finset.sum_add_distrib,← Finset.mul_sum]
  ring

theorem mix_intensity (h : TI ω) (k : TI ν) (e : bragg ν = bragg ω) :
    bragg (mix ω ν) = bragg ω := by
  have ht := ((bragg_limit h).const_mul (1/2)).add ((bragg_limit k).const_mul (1/2))
  rw [e,show 1/2*bragg ω + 1/2*bragg ω = bragg ω by ring] at ht
  exact tendsto_nhds_unique (bragg_limit (mix_ti h k)) (by simp only [mix_window]; exact ht)

theorem mix_energy (ω ν : State) (J K : ℝ) :
    densityEnergy J K (mix ω ν) = 1/2*densityEnergy J K ω + 1/2*densityEnergy J K ν := by
  have hg (x y : Cell) : gain J K (mix ω ν) x y = 1/2*gain J K ω x y + 1/2*gain J K ν x y := by
    simp only [gain,mix,Pi.add_apply,Pi.smul_apply,Complex.add_re,Complex.smul_re,smul_eq_mul,
      mul_add,Finset.sum_add_distrib,← Finset.mul_sum]
    ring
  simp only [densityEnergy,hg,Finset.sum_add_distrib,← Finset.mul_sum]
  ring

theorem gain_back (h : TI ω) (J K : ℝ) (x : Cell) : gain J K ω 0 (-x) = gain J K ω 0 x := by
  have h₁ : (0:Cell) ∈ ({0,x} : Finset Cell) := by simp
  have h₂ : x ∈ ({0,x} : Finset Cell) := by simp
  by_cases he : x = 0
  · simp [he]
  rw [← h.gain_shift J K x,add_zero,add_neg_cancel]
  exact (h.1.rep (inPatch {0,x})).gain_symm J K (x:=⟨x,h₂⟩) (y:=⟨0,h₁⟩) (by simpa)

def average (f : Cell → Cell) (ω : State) := mix ω (reflect f ω)

theorem average_min (h : Minimizes J K ω) (hi : Function.Involutive f)
    (ha : ∀ x y, f (x+y) = f x + f y) (he : densityEnergy J K (reflect f ω) = densityEnergy J K ω) :
    Minimizes J K (average f ω) ∧ bragg (average f ω) = bragg ω := by
  have ht := reflect_mem h.1 hi ha
  exact ⟨⟨mix_ti h.1 ht,fun η hη => by rw [average,mix_energy,he]; linarith only [h.2 η hη]⟩,
    mix_intensity h.1 ht (reflect_intensity hi h.1.1)⟩

end PointGroup
end Nematic
