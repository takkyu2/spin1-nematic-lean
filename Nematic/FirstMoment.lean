module

public import Nematic.Perturb

/-!
# Local susceptibility bound for all minimizing states
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace Nematic


open Matrix
variable {X : Type} [Fintype X] {J K : ℝ} {E : Bonds X} {m : Table X}
  {p : X ↪ Cell} {ω : State} {A : Mat}

def excitation (F H : Op X) : Op X :=
  Fᴴ * H * F - (1/2 : ℂ) • (Fᴴ * F * H + H * (Fᴴ * F))

namespace Weak

def responseRate (K : ℝ) (m : Table X) (F H B : Op X) (d t : ℝ) : ℝ :=
  (moment m (delta F H t)).re - K * ((moment m (cross (left ((t:ℂ) • F)) (main F t) B)).re -
    d / 2 * (m []).re)

theorem rate_cont (K : ℝ) (m : Table X) (F H B : Op X) (d : ℝ) :
    Continuous (responseRate K m F H B d) := by
  have hw := weight_cont F
  have hd := delta_cont F H
  have hl : Continuous (fun t : ℝ => left ((t:ℂ) • F)) := by
    simp_rw [left_eq,shift]
    fun_prop
  unfold responseRate moment cross main
  fun_prop

theorem rate_zero (K : ℝ) (m : Table X) (F H B : Op X) (d : ℝ) :
    responseRate K m F H B d 0 = (moment m (excitation F H)).re -
      K * ((moment m (Fᴴ * B + B * F)).re - d/2 * (m []).re) := by
  simp [responseRate,delta,main,shift,excitation,act,cross,left,denom,weight,add_comm]

theorem profit_rate (h : Rep m) (he : Simple E) (J K : ℝ) (A : Mat) (v : X → ℝ)
    (F : Op X) (t : ℝ) :
    (instrument ((t:ℂ) • F) (fun x => 2*t * v x)).profit J K E m A =
      -(4*t^2) * responseRate K m F (hamiltonian J K E) (source E A v)
        (rSize A * dirichlet E v) t := by
  rw [profit_eq h he]
  rw [delta_eq,diff_eq,moment_smul,moment_smul,Complex.re_ofReal_mul,
    Complex.re_ofReal_mul,responseRate]
  ring

end Weak

omit [Fintype X] in
theorem Neighborhood.simple {S : X → Prop} (h : Neighborhood p E S) : Simple E := by
  intro e he
  obtain ⟨a,ha⟩ := h.edges e he
  constructor
  · intro h
    rw [h] at ha
    cases a <;> simp [step] at ha
  · intro hh
    obtain ⟨b,hb⟩ := h.edges e.swap hh
    change p e.1 = p e.2 + step b at hb
    rw [ha,add_assoc] at hb
    cases a <;> cases b <;> simp [step] at hb

/-- Only here do we take the small-strength limit, after minimization in infinite volume. -/
theorem Minimizes.first_moment (h : Minimizes J K ω) (ht : 0 ≤ K+2*J) (hu : 0 ≤ -J)
    (ha : ∀ i j, (A i j).im = 0) {S : X → Prop} (hf : Neighborhood p E S)
    (v : X → ℝ) (F : Op X)
    (hq : ∀ x, ¬ S x → v x = 0 ∧ ∀ i, Commute F (unitOp x i)) :
    let μ := pull p ω
    let B := source E A v
    K * ((moment μ (Fᴴ * B + B * F)).re - rSize A * dirichlet E v / 2) ≤
      (moment μ (excitation F (hamiltonian J K E))).re := by
  let R := Weak.responseRate K (pull p ω) F (hamiltonian J K E) (source E A v)
    (rSize A * dirichlet E v)
  have hp (t : ℝ) (ht' : t ≠ 0) : 0 ≤ R t := by
    have hh := h.measure ht hu ha hf (D := Weak.instrument ((t:ℂ) • F) (fun x => 2*t*v x))
      (fun x hx => Weak.instrument_quiet (by rw [(hq x hx).1,mul_zero])
        (fun i => ((hq x hx).2 i).smul_left _))
    rw [Weak.profit_rate (h.1.1.rep p) hf.simple,neg_mul,neg_nonpos] at hh
    exact nonneg_of_mul_nonneg_right hh (by positivity)
  have hc : Continuous R := Weak.rate_cont ..
  have hh := ge_of_tendsto (hc.continuousWithinAt (x := 0) (s := {0}ᶜ)).tendsto
    (show ∀ᶠ t in 𝓝[≠] (0:ℝ), 0 ≤ R t from
      eventually_mem_nhdsWithin.mono fun t ht' => hp t ht')
  unfold R at hh
  rw [Weak.rate_zero,show pull p ω [] = 1 from h.1.1.unit,Complex.one_re,mul_one] at hh
  exact sub_nonneg.mp hh

end Nematic
