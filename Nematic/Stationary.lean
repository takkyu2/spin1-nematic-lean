module

public import Nematic.Products
public import Nematic.FirstMoment

/-!
# Stationarity of local expectations in a density minimizer
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace Nematic


namespace Stencil
open Matrix

variable {X : Type} [Fintype X] {p : X ↪ Cell} {E : Bonds X} {S : X → Prop}
  {ω : State} {J : ℝ}

theorem affine (F H : Op X) (t : ℝ) (hh : Fᴴ = -F) :
    excitation (F + (t:ℂ) • 1) H = excitation F H + (t:ℂ) • (H*F - F*H) := by
  have ha : (F + (t:ℂ) • (1:Op X))ᴴ = -F + (t:ℂ) • 1 := by
    rw [conjTranspose_add,hh,conjTranspose_smul,Complex.star_def,Complex.conj_ofReal,conjTranspose_one]
  rw [excitation,excitation,ha,hh]
  simp only [add_mul,mul_add,neg_mul,mul_neg,smul_mul_assoc,mul_smul_comm,one_mul,mul_one,
    smul_add,smul_sub,smul_neg,smul_smul]
  module

theorem noSlope {a b : ℝ} (h : ∀ t : ℝ, 0 ≤ a + t*b) : b = 0 := by
  by_contra hb
  have hh := h ((-a-1)/b)
  rw [div_mul_cancel₀ _ hb] at hh
  linarith

theorem stationary (hm : Minimizes J 1 ω) (ht : 0 ≤ 1+2*J) (hu : 0 ≤ -J)
    (he : Neighborhood p E S) (F : Op X)
    (hq : ∀ x, ¬ S x → ∀ i, Commute F (unitOp x i)) :
    let H := hamiltonian J 1 E
    (moment (pull p ω) (H*F-F*H)).re = 0 := by
  let H := hamiltonian J 1 E
  let D := F-Fᴴ
  let μ := pull p ω
  have hh : Hᴴ = H := hamiltonian_hermitian _ _ he.simple
  have ha : Dᴴ = -D := by simp [D]
  have hs : (moment μ (H*D-D*H)).re = 0 := by
    apply noSlope (a := (moment μ (excitation D H)).re)
    intro t
    have hct (x : X) (hx : ¬ S x) (i : Ind) :
        Commute (D+(t:ℂ) • 1) (unitOp x i) := by
      have hk : Commute Fᴴ (unitOp x i) := by
        have g := congrArg Matrix.conjTranspose (hq x hx i.swap).eq
        simp only [conjTranspose_mul,unitOp_adj,Prod.swap_swap] at g
        exact g.symm
      exact ((hq x hx i).sub_left hk).add_left ((Commute.one_left _).smul_left _)
    have h := hm.first_moment ht hu (A:=0) (by simp) he (fun _ => 0)
      (D+(t:ℂ) • 1) (fun x hx => ⟨rfl,hct x hx⟩)
    dsimp only at h
    rw [affine D _ t ha,moment_add _ (excitation _ _),moment_smul,Complex.add_re _ (↑t * _),Complex.re_ofReal_mul] at h
    simpa [source,dirichlet,moment,H,μ] using h
  have hr := hm.1.1.rep p
  have hk : H*D-D*H = (H*F-F*H) + (H*F-F*H)ᴴ := by
    simp only [D,conjTranspose_sub,conjTranspose_mul,hh,mul_sub,sub_mul]
    abel
  rw [hk,moment_add,hr.adj,Complex.add_re,Complex.conj_re] at hs
  exact (add_self_eq_zero.mp hs)

def within (w : Chain X) (S : X → Prop) :=
  ∀ e ∈ w, S e.2.1 ∧ S e.2.2

theorem quiet (w : Chain X) (hw : within w S) (x : X) (hx : ¬ S x) (i : Ind) :
    Commute (op w) (unitOp x i) := by
  induction w with
  | nil => simp [op]
  | cons e w ih =>
    rcases e with ⟨b,y,z⟩
    have ⟨hy,hz⟩ := hw _ List.mem_cons_self
    have h₁ : y ≠ x := fun he => hx (he ▸ hy)
    have h₂ : z ≠ x := fun he => hx (he ▸ hz)
    rw [op_cons,edge_units]
    refine Commute.mul_left ?_ (ih fun e h => hw _ (List.mem_cons_of_mem _ h))
    unfold Commute SemiconjBy
    simp only [Finset.mul_sum,Finset.sum_mul]
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun c _ => ?_
    exact (Commute.mul_left (unitOp_commute h₁ _ _) (unitOp_commute h₂ _ _)).eq

end Stencil
end Nematic
