module

public import Nematic.Infrared

/-!
# Static and Laplacian moments on real Fourier polynomials
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace Nematic


namespace Spectral

inductive Trig : Symbol → Prop
  | wave (x : Cell) : Trig (cs x)
  | add {f g : Symbol} : Trig f → Trig g → Trig (f+g)
  | scale (a : ℝ) {f : Symbol} : Trig f → Trig (a • f)

namespace Trig
variable {f g : Symbol}

protected theorem one : Trig 1 := cs_zero ▸ wave 0
protected theorem zero : Trig 0 := by simpa using scale 0 Trig.one

theorem neg (hf : Trig f) : Trig (-f) := by simpa using scale (-1) hf

theorem sub (hf : Trig f) (hg : Trig g) : Trig (f-g) := by
  rw [sub_eq_add_neg]
  exact hf.add hg.neg

theorem wave_mul (x : Cell) (h : Trig f) : Trig (cs x * f) := by
  induction h with
  | wave y => rw [cs_mul]; exact scale _ ((wave _).add (wave _))
  | add _ _ h₁ h₂ => rw [mul_add]; exact h₁.add h₂
  | scale a _ ih => rw [mul_smul_comm]; exact scale _ ih

theorem mul (hf : Trig f) (hg : Trig g) : Trig (f*g) := by
  induction hf with
  | wave x => exact wave_mul x hg
  | add _ _ h₁ h₂ => rw [add_mul]; exact h₁.add h₂
  | scale a _ ih => rw [smul_mul_assoc]; exact scale _ ih

theorem pow (hf : Trig f) (n : ℕ) : Trig (f^n) := by
  induction n with
  | zero => rw [pow_zero]; exact Trig.one
  | succ n ih => rw [pow_succ]; exact ih.mul hf

theorem sum {I : Type} (s : Finset I) {f : I → Symbol} (hf : ∀ i ∈ s, Trig (f i)) :
    Trig (∑ i ∈ s, f i) := by
  induction s using Finset.induction_on with
  | empty => rw [Finset.sum_empty]; exact Trig.zero
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi]
    exact (hf i (Finset.mem_insert_self ..)).add
      (ih fun j hj => hf j (Finset.mem_insert_of_mem hj))

theorem gamma_trig : Trig gamma := scale _ ((wave _).add (wave _))
end Trig

variable {ω : State} {S M : Functional}

theorem Spectrum.one (h : Spectrum (qCorr ω 0) S) (hl : Local ω) : S 1 = 1/3 := by
  rw [← cs_zero,h.coeff,qCorr_diag hl]

theorem stiffness_coeff (hs : Spectrum (qCorr ω 0) S) (v : Cell) :
    stiffness ω v = 4 * S ((1-gamma)*cs v) := by
  simp only [stiffness,lap,← hs.coeff,Fintype.sum_bool,gamma,sub_mul,one_mul,
    smul_mul_assoc,add_mul,mul_comm (cs _) (cs v),cs_mul,map_sub,map_add,map_smul,smul_eq_mul]
  ring

theorem link (hs : Spectrum (qCorr ω 0) S) (hm : Spectrum (stiffness ω) M)
    {P : Symbol} (hp : Trig P) : M P = 4 * S ((1-gamma)*P) := by
  induction hp with
  | wave x => rw [hm.coeff,stiffness_coeff hs]
  | add _ _ i j => rw [mul_add,map_add,map_add,i,j]; ring
  | scale a _ i => rw [mul_smul_comm,map_smul,map_smul,i]; simp only [smul_eq_mul]; ring

def smooth : Symbol := (1/2 : ℝ) • ((1:Symbol) + gamma)
def highPass (n : ℕ) : Symbol := (1/8:ℝ) • ∑ i ∈ Finset.range n, smooth^i

theorem smooth_trig : Trig smooth := Trig.scale _ (Trig.one.add Trig.gamma_trig)
theorem highPass_trig (n : ℕ) : Trig (highPass n) :=
  Trig.scale _ (Trig.sum _ (fun _ _ => smooth_trig.pow _))

theorem smooth_range (k : Zone) : smooth k ∈ Set.Icc (0:ℝ) 1 := by
  change (1/2:ℝ) * (1 + gamma k) ∈ _
  have hh := abs_le.mp (g_bound k)
  constructor <;> linarith

theorem highPass_nn (n : ℕ) (k : Zone) : 0 ≤ highPass n k := by
  simp only [highPass,ContinuousMap.smul_apply,smul_eq_mul,ContinuousMap.sum_apply,
    ContinuousMap.pow_apply]
  have := (smooth_range k).1
  positivity

theorem highPass_identity (n : ℕ) :
    (4:ℝ) • ((1-gamma) * highPass n) = 1 - smooth^n := by
  have he := geom_sum_mul_neg smooth n
  rw [mul_comm] at he
  rw [← he,highPass,mul_smul_comm,smul_smul,← smul_mul_assoc]
  congr 1
  unfold smooth
  module

theorem extract (hs : Spectrum (qCorr ω 0) S) (hm : Spectrum (stiffness ω) M)
    {W : Symbol} (ht : Trig W) (n : ℕ) :
    M (highPass n * W) = S W - S (smooth^n * W) := by
  rw [link hs hm ((highPass_trig n).mul ht),← mul_assoc,← smul_eq_mul,← map_smul,
    ← smul_mul_assoc,highPass_identity,sub_mul,one_mul,map_sub]

end Spectral
end Nematic
