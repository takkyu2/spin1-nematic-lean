module

public import Nematic.Functional

/-!
# The constant Fourier coefficient as an average over finite wave-number grids
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace Nematic


namespace Spectral
section Character

-- Orthogonality follows the finite character calculation in the companion repository square-xy-bec-lean.
variable {L : ℕ}

def tone (p x : Site L) : ℂ := ZMod.stdAddChar (p.1*x.1+p.2*x.2)

theorem tone_symm (p x : Site L) : tone p x = tone x p := by
  simp only [tone,mul_comm]

@[simp] theorem tone_zero (p : Site L) : tone p 0 = 1 := by
  simp [tone,AddChar.map_zero_eq_one]

@[simp] theorem zero_tone (x : Site L) : tone 0 x = 1 := by rw [tone_symm,tone_zero]

theorem tone_add (p x y : Site L) : tone p (x+y) = tone p x * tone p y := by
  rw [tone,tone,tone,← AddChar.map_add_eq_mul]
  congr 1
  simp only [Prod.fst_add,Prod.snd_add,mul_add]
  abel

theorem add_tone (p q x : Site L) : tone (p+q) x = tone p x * tone q x := by
  rw [tone_symm,tone_add,tone_symm x,tone_symm x]

@[simp] theorem norm_tone (p x : Site L) : ‖tone p x‖ = 1 := by
  rw [tone,ZMod.stdAddChar_apply,Circle.norm_coe]

theorem tone_conj (p x : Site L) : conj (tone p x) * tone p x = 1 := by
  rw [Complex.conj_mul',norm_tone]
  norm_num

theorem tone_neg (p x : Site L) : tone p (-x) = conj (tone p x) := by
  apply mul_right_cancel₀ (norm_ne_zero_iff.mp (by simp : ‖tone p x‖ ≠ 0))
  rw [← tone_add,neg_add_cancel,tone_zero,tone_conj]

theorem neg_tone (p x : Site L) : tone (-p) x = conj (tone p x) := by
  rw [tone_symm,tone_neg,tone_symm x]

theorem tone_sub (p x y : Site L) : tone p (x-y) = tone p x * conj (tone p y) := by
  rw [sub_eq_add_neg,tone_add,tone_neg]

theorem sub_tone (p q x : Site L) : tone (p-q) x = tone p x * conj (tone q x) := by
  rw [sub_eq_add_neg,add_tone,neg_tone]

def component (p : Site L) (k : Bool) : Coord L := if k then p.2 else p.1

theorem tone_axis (p : Site L) (k : Bool) :
    tone p (project L (step k)) = ZMod.stdAddChar (component p k) := by
  cases k <;> simp [tone,project,step,component]

theorem eq_of_tone {p q : Site L} (h : ∀ x, tone p x = tone q x) : p = q := by
  have he (k) := h (project L (step k))
  simp only [tone_axis,ZMod.injective_stdAddChar.eq_iff] at he
  exact Prod.ext (he false) (he true)

theorem sum_tone (p : Site L) : ∑ x, tone p x = if p=0 then (volume L:ℂ) else 0 := by
  split
  · rename_i hp
    simp [hp,volume]
  · rename_i hp
    by_contra hn
    apply hp
    apply eq_of_tone
    intro y
    apply mul_right_cancel₀ hn
    rw [zero_tone,one_mul,Finset.mul_sum]
    simp only [← tone_add]
    exact Equiv.sum_comp (Equiv.addLeft y) (tone p)


def grid (p : Site L) : Zone := (ZMod.toCircle p.1,ZMod.toCircle p.2)

theorem grid_tone (p : Site L) (x : Cell) : (plane (grid p) x : ℂ) = tone p (project L x) := by
  simp only [plane,grid,← AddChar.map_zsmul_eq_zpow,← AddChar.map_add_eq_mul,
    zsmul_eq_mul,tone,project,mul_comm (p.1),mul_comm (p.2)]
  rfl

def gridAvg (L : ℕ) : Functional where
  toFun f := (∑ p : Site L, f (grid p)) / volume L
  map_add' _ _ := by simp [Finset.sum_add_distrib,add_div]
  map_smul' c f := by simp [← Finset.mul_sum,mul_div_assoc]

theorem grid_inc (L : ℕ) : Increasing (gridAvg L) := by
  intro f g h
  exact div_le_div_of_nonneg_right (Finset.sum_le_sum fun p _ => h (grid p)) (volume_pos L).le

theorem grid_one (L : ℕ) : gridAvg L 1 = 1 := by
  change (∑ _p : Site L, (1:ℝ)) / volume L = 1
  rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,mul_one]
  exact div_self (volume_pos L).ne'

theorem grid_cs (L : ℕ) (x : Cell) :
    gridAvg L (cs x) = if project L x = 0 then 1 else 0 := by
  have hh := congrArg Complex.re (sum_tone (project L x))
  rw [Complex.re_sum] at hh
  change (∑ p : Site L, (plane (grid p) x : ℂ).re) / volume L = _
  simp only [grid_tone,fun p => tone_symm p (project L x)]
  rw [hh]
  split
  · rw [Complex.ofReal_re,div_self (volume_pos L).ne']
  · simp

end Character

def uniform : Functional := Classical.choose (cluster gridAvg grid_inc grid_one)
theorem uniform_cluster : Cluster gridAvg uniform :=
  Classical.choose_spec (cluster gridAvg grid_inc grid_one)
theorem uniform_inc : Increasing uniform := uniform_cluster.inc

@[simp] theorem uniform_one : uniform 1 = 1 :=
  uniform_cluster.value _ (by simpa only [grid_one] using
    (tendsto_const_nhds (x := (1:ℝ)) (f := atTop (α := ℕ))))

theorem uniform_cs (x : Cell) : uniform (cs x) = if x=0 then 1 else 0 := by
  apply uniform_cluster.value
  apply tendsto_const_nhds.congr'
  filter_upwards [project_eventually_eq x 0] with L h
  rw [grid_cs]
  simp [show project L x = 0 ↔ x = 0 from
    ⟨fun e => h (e.trans (project_zero L).symm),fun e => e ▸ project_zero L⟩]

end Spectral
end Nematic
