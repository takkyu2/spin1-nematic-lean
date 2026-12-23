module

public import Nematic.Split

/-!
# Action of Cartesian matrix units across a reflection plane
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace Nematic


namespace Mirror
open Matrix
variable {X I : Type} [Fintype X] [Fintype I]

def siteMean (ψ : Wave X) (x : X) (a : Ind) := (ev ψ (unitOp x a)).re
def prodMean (ψ : Wave X) (x y : X) (a b : Ind) :=
  (ev ψ (unitOp x a * unitOp y b)).re

theorem site_swap (ψ : Wave X) (x : X) (a : Ind) :
    siteMean ψ x a.swap = siteMean ψ x a := by
  rw [siteMean,siteMean,← unitOp_adj,ev_adjoint,Complex.conj_re]

theorem prod_swap (ψ : Wave X) (x y : X) (a b : Ind) :
    prodMean ψ y x b.swap a.swap = prodMean ψ x y a b := by
  rw [prodMean,prodMean,← unitOp_adj,← unitOp_adj,← conjTranspose_mul,ev_adjoint,Complex.conj_re]

namespace Cut

variable (d : Cut X I)

def first (ψ : Wave X) := d.unpack (left (d.pack ψ))
def second (ψ : Wave X) := d.unpack (right (d.pack ψ))

omit [Fintype X] in
@[simp] theorem pack_first (ψ : Wave X) : d.pack (d.first ψ) = left (d.pack ψ) := by simp [first]
omit [Fintype X] in
@[simp] theorem pack_second (ψ : Wave X) : d.pack (d.second ψ) = right (d.pack ψ) := by simp [second]

theorem first_mass (ψ : Wave X) : mass (d.first ψ) = mass ψ := by
  rw [d.mass_pack,d.mass_pack,pack_first,cross_left]

theorem second_mass (ψ : Wave X) : mass (d.second ψ) = mass ψ := by
  rw [d.mass_pack,d.mass_pack,pack_second,cross_right]


theorem act_l (i : I) (a : Ind) : d.Acting (unitOp (d.l i) a) (unitOp i a) 1 := by
  intro ψ
  rw [conjTranspose_one,mul_one]
  ext σ τ
  change (unitOp (d.l i) a *ᵥ ψ) (d.join (σ,τ)) =
    (unitOp i a *ᵥ (fun z => ψ (d.join (z,τ)))) σ
  rw [unitOp_apply,unitOp_apply,join_l,update_l]

theorem act_r (i : I) (a : Ind) : d.Acting (unitOp (d.r i) a) 1 (unitOp i a) := by
  intro ψ
  rw [one_mul]
  ext σ τ
  change (unitOp (d.r i) a *ᵥ ψ) (d.join (σ,τ)) = _
  rw [unitOp_apply,join_r,update_r]
  have he : (d.pack ψ * (unitOp i a)ᴴ) σ τ =
      (unitOp i a *ᵥ (fun z => ψ (d.join (σ,z)))) τ := by
    simp only [Matrix.mul_apply,Matrix.mulVec,dotProduct,conjTranspose_apply,
      Complex.star_def,pack,unitOp,Matrix.of_apply,apply_ite (starRingEnd ℂ),map_one,map_zero]
    apply Finset.sum_congr rfl
    intro j _
    split <;> simp
  rw [he,unitOp_apply]

theorem both (ψ : Wave X) (i : I) (a b : Ind) :
    prodMean ψ (d.l i) (d.r i) a b = cross (d.pack ψ) (unitOp i a) (unitOp i b) := by
  simpa only [prodMean,one_mul,mul_one] using ((d.act_l i a).mul (d.act_r i b)).ev ψ

theorem mean_l (ψ : Wave X) (i : I) (a : Ind) :
    siteMean ψ (d.l i) a = cross (d.pack ψ) (unitOp i a) 1 := (d.act_l i a).ev ψ

theorem mean_r (ψ : Wave X) (i : I) (a : Ind) :
    siteMean ψ (d.r i) a = cross (d.pack ψ) 1 (unitOp i a) := (d.act_r i a).ev ψ

theorem pair_l (ψ : Wave X) (i j : I) (a b : Ind) :
    prodMean ψ (d.l i) (d.l j) a b = cross (d.pack ψ) (unitOp i a * unitOp j b) 1 := by
  simpa only [prodMean,one_mul] using ((d.act_l i a).mul (d.act_l j b)).ev ψ

theorem pair_r (ψ : Wave X) (i j : I) (a b : Ind) :
    prodMean ψ (d.r i) (d.r j) a b = cross (d.pack ψ) 1 (unitOp i a * unitOp j b) := by
  simpa only [prodMean,one_mul] using ((d.act_r i a).mul (d.act_r j b)).ev ψ

theorem diff (ψ : Wave X) (hm : mass ψ = 1) (i : I) (a b : Ind) :
    2 * prodMean ψ (d.l i) (d.r i) a b +
      (siteMean ψ (d.l i) a - siteMean ψ (d.r i) b)^2 ≤
      prodMean (d.first ψ) (d.l i) (d.r i) a a +
      prodMean (d.second ψ) (d.l i) (d.r i) b b := by
  rw [d.mass_pack] at hm
  rw [both,both,both,pack_first,pack_second,mean_l,mean_r]
  exact reflected_bound _ hm _ _

end Cut
end Mirror
end Nematic
