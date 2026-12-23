module

public import Nematic.Mirror

/-!
# Square symmetrization without any symmetry assumption on the given state
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace Nematic


namespace PointGroup

def flipX (x : Cell) : Cell := (-x.1,x.2)
def flipY (x : Cell) : Cell := (x.1,-x.2)
def turn (x : Cell) : Cell := x.swap
def move (t a b : Bool) (x : Cell) : Cell :=
  let y : Cell := (if a then -x.1 else x.1, if b then -x.2 else x.2)
  if t then y.swap else y

structure Symmetric (ω : State) : Prop where
  x : reflect flipX ω = ω
  y : reflect flipY ω = ω
  t : reflect turn ω = ω

variable {ω ν : State} {f g m : Cell → Cell} {J K : ℝ}

theorem Symmetric.act (h : Symmetric ω) (t a b : Bool) :
    reflect (move t a b) ω = ω := by
  have hc (s r : Cell → Cell) (h₁ : reflect s ω = ω) (h₂ : reflect r ω = ω) :
      reflect (s ∘ r) ω = ω := by
    ext v
    have he : reflect r (reflect s ω) = ω := by rw [h₁,h₂]
    simpa only [reflect,relabel_comp] using congrFun he v
  cases t <;> cases a <;> cases b
  · ext v; change ω (relabel id v) = ω v; rw [relabel_id]
  · exact h.y
  · exact h.x
  · exact hc _ _ h.x h.y
  · exact h.t
  · exact hc _ _ h.t h.y
  · exact hc _ _ h.t h.x
  · exact hc _ _ h.t (hc _ _ h.x h.y)

theorem average_fixed (hi : Function.Involutive f) (ω : State) :
    reflect f (average f ω) = average f ω := by
  change mix (reflect f ω) (reflect f (reflect f ω)) = mix ω (reflect f ω)
  rw [reflect_twice hi,mix,mix,add_comm]

theorem average_inherits (h : reflect g ω = ω) (h' : reflect m ω = ω) (he : f ∘ g = m ∘ f) :
    reflect g (average f ω) = average f ω := by
  have hv : reflect g (reflect f ω) = reflect f (reflect m ω) := by
    ext v; simp only [reflect,relabel_comp,he]
  change mix (reflect g ω) (reflect g (reflect f ω)) = mix ω (reflect f ω)
  rw [hv,h,h']

theorem gain_reflect (f : Cell → Cell) (ω : State) (J K : ℝ) (x y : Cell) :
    gain J K (reflect f ω) x y = gain J K ω (f x) (f y) := rfl

theorem symmetric_minimum (h : Minimizes J K ω) :
    ∃ ν, Minimizes J K ν ∧ Symmetric ν ∧ bragg ν = bragg ω := by
  have ix : Function.Involutive flipX := by intro x; simp [flipX]
  have iy : Function.Involutive flipY := by intro x; simp [flipY]
  have it : Function.Involutive turn := fun _ => rfl
  obtain ⟨hx,ex⟩ := average_min h ix (by intro x y; simp [flipX,add_comm]) (by
    simp only [densityEnergy,gain_reflect,Fintype.sum_bool,
      show flipX 0 = 0 by simp [flipX],show flipX (step true) = step true by simp [step,flipX],
      show flipX (step false) = -step false by simp [step,flipX],gain_back h.1])
  obtain ⟨hy,ey⟩ := average_min hx iy (by intro x y; simp [flipY,add_comm]) (by
    simp only [densityEnergy,gain_reflect,Fintype.sum_bool,
      show flipY 0 = 0 by simp [flipY],show flipY (step false) = step false by simp [step,flipY],
      show flipY (step true) = -step true by simp [step,flipY],gain_back hx.1])
  obtain ⟨ht,et⟩ := average_min hy it (fun _ _ => rfl) (by
    simp only [densityEnergy,gain_reflect,Fintype.sum_bool,
      show turn 0 = 0 by rfl,show turn (step false) = step true by rfl,
      show turn (step true) = step false by rfl,add_comm])
  have h₁ := average_fixed ix ω
  have h₂ := average_fixed iy (average flipX ω)
  have h₃ := average_inherits (f:=flipY) h₁ h₁ rfl
  exact ⟨_,ht,⟨average_inherits h₃ h₂ rfl,average_inherits h₂ h₃ rfl,average_fixed it _⟩,
    et.trans (ey.trans ex)⟩

theorem Symmetric.bonds (h : Symmetric ω) (a : Bool) :
    cBond ω a = cBond ω false ∧ dBond ω a = dBond ω false := by
  cases a
  · exact ⟨rfl,rfl⟩
  · have he (x y : Cell) (f : Cell → Cell) :
        qCorr (reflect f ω) x y = qCorr ω (f x) (f y) ∧
        dCorr (reflect f ω) x y = dCorr ω (f x) (f y) := ⟨rfl,rfl⟩
    have hp := he 0 (step false) turn
    rw [h.t,show turn 0 = 0 by rfl,show turn (step false) = step true by rfl] at hp
    exact ⟨hp.1.symm,hp.2.symm⟩

theorem Symmetric.low (h : Symmetric ω) (J K : ℝ) (a : Bool) :
    lowCoeff J K ω a = lowCoeff J K ω false := by
  rw [lowCoeff,lowCoeff,(h.bonds a).1,(h.bonds a).2]

theorem Symmetric.high (h : Symmetric ω) (J K : ℝ) (a : Bool) :
    highCoeff J K ω a = highCoeff J K ω false := by
  rw [highCoeff,highCoeff,(h.bonds a).1,(h.bonds a).2]

theorem Symmetric.energy (h : Symmetric ω) (ht : TI ω) (J K : ℝ) :
    densityEnergy J K ω = -2*(K*(4/3 + 5*cBond ω false)+3*(K+2*J)*dBond ω false) := by
  have he (a : Bool) : gain J K ω 0 (step a) =
      K*(4/3 + 5*cBond ω false)+3*(K+2*J)*dBond ω false := by
    rw [gain_corr ht.1,← (h.bonds a).1,← (h.bonds a).2]
    rfl
  rw [densityEnergy,Fintype.sum_bool,he,he]
  ring

end PointGroup

theorem Minimizes.normalized {J K : ℝ} {ω : State} (h : Minimizes J K ω) (hk : 0 < K) :
    Minimizes (J/K) 1 ω := by
  have he (ν : State) : densityEnergy J K ν = K * densityEnergy (J/K) 1 ν := by
    simp only [densityEnergy,gain,Finset.sum_add_distrib,← Finset.mul_sum]
    field_simp
  refine ⟨h.1,fun η hη => ?_⟩
  have hh := h.2 η hη
  rw [he,he] at hh
  exact le_of_mul_le_mul_left hh hk

end Nematic
