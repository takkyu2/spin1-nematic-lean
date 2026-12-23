module

public import Nematic.Ladder

/-!
# An eigenvalue test in the zero magnetic sector
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace Nematic


namespace Angular
open Matrix

variable {X : Type} [Fintype X] {A : Op X} {c : ℂ} {u : Wave X} {m : ℤ}

def Eigen (A : Op X) (c : ℂ) (u : Wave X) := A *ᵥ u = c • u
def Charged (m : ℤ) (u : Wave X) := ∀ σ, level σ ≠ m → u σ = 0

theorem charged_iff : Charged m u ↔ Eigen (zOp X) m u := by
  constructor
  · intro h
    ext σ : 1
    rw [z_mul,Pi.smul_apply,smul_eq_mul]
    by_cases hs : level σ = m
    · rw [hs]
    · rw [h σ hs,mul_zero,mul_zero]
  · intro h σ hs
    have hh := congrFun h σ
    rw [z_mul,Pi.smul_apply,smul_eq_mul,← sub_eq_zero,← sub_mul] at hh
    exact (mul_eq_zero.mp hh).resolve_left (sub_ne_zero.mpr (by exact_mod_cast hs))

theorem mag_blocks (hz : Commute A (zOp X)) (σ τ : Config X) (h : level σ ≠ level τ) :
    A σ τ = 0 := by
  have he := congrArg (fun B : Op X => B σ τ) hz.eq
  rw [z_diag,mul_diagonal,diagonal_mul,mul_comm,← sub_eq_zero,← sub_mul] at he
  exact (mul_eq_zero.mp he).resolve_left (sub_ne_zero.mpr (by exact_mod_cast h.symm))

theorem separate (hz : Commute A (zOp X)) (hu : Eigen A c u) (hn : u ≠ 0) :
    ∃ (m : ℤ) (v : Wave X), Eigen A c v ∧ v ≠ 0 ∧ Charged m v := by
  obtain ⟨σ,hσ⟩ := Function.ne_iff.mp hn
  let m := level σ
  let v : Wave X := fun t => if level t = m then u t else 0
  refine ⟨m,v,?_,fun hv => hσ (by simpa [v,m] using congrFun hv σ),fun t ht => by simp [v,ht]⟩
  funext s
  have he : (A *ᵥ v) s = if level s=m then (A *ᵥ u) s else 0 := by
    simp only [mulVec,dotProduct,Finset.ite_sum_zero]
    refine Finset.sum_congr rfl fun t _ => ?_
    by_cases h : level s = level t
    · simp [h,v,mul_ite]
    · simp [mag_blocks hz s t h]
  rw [he,show A *ᵥ u = _ from hu]
  simp [v,mul_ite]

theorem carried {B : Op X} (hh : Commute A B) (hu : Eigen A c u) :
    Eigen A c (B *ᵥ u) := by
  rw [Eigen,mulVec_mulVec,hh.eq,← mulVec_mulVec,show A *ᵥ u = _ from hu,mulVec_smul]

theorem successor {B : Op X} {k : ℤ}
    (hs : zOp X * B - B * zOp X = (k:ℂ) • B) (hu : Charged m u) :
    Charged (m+k) (B *ᵥ u) := by
  have he := charged_iff.mp hu
  rw [charged_iff,Eigen,mulVec_mulVec,sub_eq_iff_eq_add.mp hs,add_mulVec,smul_mulVec,
    ← mulVec_mulVec,show zOp X *ᵥ u = _ from he,mulVec_smul,Int.cast_add,add_smul,add_comm]

theorem ev_eigen (hu : Eigen A c u) : ev u A = c * mass u := by
  rw [← ev_one,ev,ev,one_mulVec,show A *ᵥ u = _ from hu,Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => by simp [mul_left_comm]

theorem positive_mass (hu : u ≠ 0) : 0 < mass u := by
  obtain ⟨i,hi⟩ := Function.ne_iff.mp hu
  exact Finset.sum_pos' (fun _ _ => sq_nonneg _)
    ⟨i,Finset.mem_univ _,sq_pos_of_ne_zero (norm_ne_zero_iff.mpr hi)⟩

theorem moved {B : Op X} (h : Bᴴ * B - B * Bᴴ = zOp X)
    (hu : Charged m u) (hn : u ≠ 0) :
    (0 < m → B *ᵥ u ≠ 0) ∧ (m < 0 → Bᴴ *ᵥ u ≠ 0) := by
  have he := congrArg (fun M => (ev u M).re) h
  have ha : ev u (B * Bᴴ) = mass (Bᴴ *ᵥ u) := by
    simpa only [conjTranspose_conjTranspose] using ev_square u Bᴴ
  rw [ev_sub,ev_square,ha,ev_eigen (charged_iff.mp hu),Complex.sub_re,
    Complex.ofReal_re,Complex.ofReal_re] at he
  have hcast : (((m:ℂ)*mass u):ℂ).re = m * mass u := by simp
  rw [hcast] at he
  have hz : mass (0 : Wave X) = 0 := by simp [mass]
  have hp := positive_mass hn
  constructor
  · intro h0 h1
    rw [h1,hz] at he
    have hm : (0:ℝ) < m := by exact_mod_cast h0
    linarith only [he,mul_pos hm hp,mass_nonneg (Bᴴ *ᵥ u)]
  · intro h0 h1
    rw [h1,hz] at he
    have hm : (m:ℝ) < 0 := by exact_mod_cast h0
    linarith only [he,mul_neg_of_neg_of_pos hm hp,mass_nonneg (B *ᵥ u)]

theorem zero_level (hA : A.IsHermitian) (hR : Commute (raiseOp X) A)
    (hu : Eigen A c u) (hn : u ≠ 0) :
    ∃ v : Wave X, Eigen A c v ∧ v ≠ 0 ∧ Charged 0 v := by
  let R := raiseOp X
  have hr : Commute A Rᴴ := by
    have hh := congrArg Matrix.conjTranspose hR.eq
    rw [conjTranspose_mul,conjTranspose_mul,hA.eq] at hh
    exact hh
  have ⟨hz,hs⟩ := raise_rel X
  have hm : Commute A (zOp X) := by
    rw [← hz]
    exact (hR.symm.mul_right hr).sub_right (hr.mul_right hR.symm)
  obtain ⟨k,v,hv,hv',hk⟩ := separate hm hu hn
  have low : zOp X * Rᴴ - Rᴴ * zOp X = ((-1:ℤ):ℂ) • Rᴴ := by
    have hh := congrArg Matrix.conjTranspose hs
    rw [conjTranspose_sub,conjTranspose_mul,conjTranspose_mul,z_star] at hh
    rw [Int.cast_neg,Int.cast_one,neg_smul,one_smul]
    exact (neg_sub _ _).symm.trans (congrArg Neg.neg hh)
  have high : zOp X * R - R * zOp X = ((1:ℤ):ℂ) • R := by simpa using hs
  have hcomm : (Rᴴ)ᴴ * Rᴴ - Rᴴ * (Rᴴ)ᴴ = zOp X := by
    rw [conjTranspose_conjTranspose]; exact hz
  suffices ∀ n : ℕ, ∀ (j : ℤ) (ψ : Wave X), j.natAbs ≤ n → Eigen A c ψ → ψ ≠ 0 →
      Charged j ψ → ∃ v : Wave X, Eigen A c v ∧ v ≠ 0 ∧ Charged 0 v from
    this k.natAbs k v le_rfl hv hv' hk
  intro n
  induction n with
  | zero =>
    intro j ψ hj hψ hψ' hq
    exact ⟨ψ,hψ,hψ', (show j=0 by omega) ▸ hq⟩
  | succ n ih =>
    intro j ψ hj hψ hψ' hq
    have mv := moved hcomm hq hψ'
    rw [conjTranspose_conjTranspose] at mv
    rcases lt_trichotomy j 0 with hj'|hj'|hj'
    · exact ih (j+1) _ (by omega) (carried hR.symm hψ) (mv.2 hj') (successor high hq)
    · exact ⟨ψ,hψ,hψ',hj' ▸ hq⟩
    · exact ih (j+ -1) _ (by omega) (carried hr hψ) (mv.1 hj') (successor low hq)

open scoped ComplexOrder in
theorem check_magnetic (hA : A.IsHermitian) (hr : Commute (raiseOp X) A)
    (h : ∀ t : ℝ, ∀ v : Wave X, Eigen A t v → v ≠ 0 → Charged 0 v → 0 ≤ t) :
    A.PosSemidef := by
  rw [hA.posSemidef_iff_eigenvalues_nonneg]
  intro i
  have ht : Eigen A (hA.eigenvalues i : ℂ) ⇑(hA.eigenvectorBasis i) := by
    rw [Eigen,hA.mulVec_eigenvectorBasis]
    ext j : 1
    simp
  have hu : ⇑(hA.eigenvectorBasis i) ≠ (0 : Wave X) :=
    (WithLp.ofLp_eq_zero 2).ne.2 (hA.eigenvectorBasis.orthonormal.ne_zero i)
  obtain ⟨v,hv,hn,hm⟩ := zero_level hA hr ht hu
  exact h _ _ hv hn hm

end Angular
end Nematic
