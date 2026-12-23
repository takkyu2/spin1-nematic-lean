module

public import Nematic.ParityAction

/-!
# Conversion of reduced real Gram bounds to positivity of the quantum operator
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace Nematic


namespace Tile.Atlas
open Matrix Angular Ledger Gram

variable {m n s : ℕ} {P : Page} {t : ℝ}

theorem nonnegative_eigen (hp : ValidRows m s P) (z : Fin m → ℂ)
    (h : ∀ i : Fin m, ∑ j : Fin m, (coeff s P i j:ℂ) * z j =
      (P i).weight * (t:ℂ) * z i)
    (k : Fin m) (hn : z k ≠ 0) : 0 ≤ t := by
  have he : ∃ L : ℂ →ₗ[ℝ] ℝ, L (z k) ≠ 0 := by
    by_cases hr : (z k).re ≠ 0
    · exact ⟨Complex.reLm,hr⟩
    · exact ⟨Complex.imLm,fun hh => hn (Complex.ext (not_ne_iff.mp hr) hh)⟩
  obtain ⟨L,hL⟩ := he
  let x i := L (z i)
  have eqn (i : Fin m) : ∑ j : Fin m, (coeff s P i j:ℝ) * x j = (P i).weight * t * x i := by
    have e := congrArg (fun w => L w) (h i)
    have ha (a : ℤ) (w : ℂ) : L (a*w) = a*L w := by
      simpa [Complex.real_smul] using L.map_smul (a:ℝ) w
    have hb (w : ℂ) : L ((P i).weight * (t:ℂ) * w) = (P i).weight * t * L w := by
      simpa [Complex.real_smul] using L.map_smul ((P i).weight*t : ℝ) w
    simpa only [map_sum,ha,hb,x] using e
  have hz := nonnegative hp x
  have h₀ : 0 ≤ t * (∑ i : Fin m, (P i).weight * (x i)^2) := by
    rw [Finset.mul_sum]
    refine hz.trans (le_of_eq (Finset.sum_congr rfl fun i _ => ?_))
    simp_rw [mul_assoc,← Finset.mul_sum,eqn]
    ring
  have hu : 0 < ∑ i : Fin m, (P i).weight * (x i)^2 := by
    refine Finset.sum_pos' (fun _ _ => by positivity) ⟨k,Finset.mem_univ _,?_⟩
    exact mul_pos (by exact_mod_cast (valid_weight hp k.isLt).1) (sq_pos_of_ne_zero hL)
  exact nonneg_of_mul_nonneg_left h₀ hu

variable {D : Atlas} {F : Frame n} {l : Deck n}

structure Certified (D : Atlas) (F : Frame n) (l : Deck n) (s : ℕ)
    (book : ℕ → Page) : Prop where
  coverage : D.Covered F 0 (3^n)
  projection : ∀ q < F.count, D.MatchesPage (F.build l) q (book q)
  forcedZeros : ∀ q < F.count, D.fixed F q (book q) = true
  positive : ∀ q < F.count, ValidRows D.dim s (book q)

open scoped ComplexOrder in
theorem Certified.operator_positive {book : ℕ → Page}
    (h : D.Certified F l s book) (hv : valid l) :
    (operator (F.build l) + ((s:ℤ):ℂ) • (1 : Op (Fin n))).PosSemidef := by
  apply sector_test hv F
  intro p t v he hn hz hs
  rw [Int.cast_natCast] at he
  obtain ⟨j,hj,hz'⟩ := some_sample h.coverage hz hs hn
  have hp := h.positive p.key p.bound
  apply nonnegative_eigen hp (fun j => D.sample v j) _ ⟨j,hj⟩ hz'
  exact equation h.coverage hz hs (F.valid_build hv) (h.forcedZeros _ p.bound)
    (h.projection _ p.bound) hp he

end Tile.Atlas
end Nematic
