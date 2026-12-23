module

public import Nematic.OrbitCover

/-!
# Action of an unshifted operator on parity amplitudes
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace Nematic


namespace Tile.Atlas
open Matrix Angular Ledger Digits Gram

variable {n : ℕ} {v : Wave (Fin n)} {F : Frame n} {p : Parity F} {D : Atlas}

def weighted (f : ℕ → ℤ) (r : Row) := (r.map fun z => z.2 * f z.1).sum

theorem w_cons (f : ℕ → ℤ) (i : ℕ) (w : ℤ) (r : Row) :
    weighted f ((i,w)::r) = w * f i + weighted f r := by simp [weighted]

def computed (D : Atlas) (n q : ℕ) (r : Row) (j : ℕ) :=
  weighted (fun t => on q (D.lookup n t) j) r

theorem computed_bound (D : Atlas) (n q : ℕ) (r : Row) (j : ℕ) :
    |D.computed n q r j| ≤ Ledger.size r := by
  have ho (a : ℕ) : |on q a j| ≤ 1 := by
    unfold on orientation
    split_ifs <;> simp [unit_sign]
  unfold computed
  induction r with
  | nil => simp [weighted,Ledger.size]
  | cons z r ih =>
    rcases z with ⟨t,w⟩
    rw [w_cons,size_cons]
    refine (abs_add_le _ _).trans (add_le_add ?_ ih)
    rw [abs_mul]
    exact mul_le_of_le_one_right (abs_nonneg _) (ho _)

theorem matrix_entry (h : D.Covered F 0 (3^n)) (hz : Charged 0 v) (hs : Agrees p v)
    (r : Row) : linear (fun t => v (unrank n t)) r =
    ∑ j ∈ Finset.range D.dim, (D.computed n p.key r j:ℂ) * D.sample v j := by
  induction r with
  | nil => simp [computed,weighted]
  | cons z r ih =>
    rcases z with ⟨t,w⟩
    rw [linear_cons,evaluate h hz hs t,ih,Finset.mul_sum,← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [computed,computed,w_cons,Int.cast_add,Int.cast_mul,add_mul,mul_assoc]

def MatchesPage (D : Atlas) (l : Deck n) (q : ℕ) (P : Page) := ∀ i < D.dim, ∀ j < D.dim,
  D.computed n q (outputRow l (D.rep i)) j = (rawDigit P i j:ℤ) - shiftBias

variable {l : Deck n} {s : ℕ} {P : Page} {t : ℝ}

theorem act_sample (h : D.Covered F 0 (3^n)) (hz : Charged 0 v) (hs : Agrees p v)
    (hl : valid l) (hr : D.fixed F p.key P = true) (hm : D.MatchesPage l p.key P)
    (he : Eigen (operator l + (s:ℂ) • (1 : Op (Fin n))) t v) {i : ℕ} (hi : i < D.dim) :
    (∑ j ∈ Finset.range D.dim, ((kept P i j:ℂ) - shiftBias) * D.sample v j) =
      ((t:ℂ) - s) * D.sample v i := by
  have hh := forced hr hs i hi
  by_cases hc : (P i).cancel = 0
  · have h₀ := congrFun he (unrank n (D.rep i))
    change (_ *ᵥ v) _ = _ at h₀
    rw [add_mulVec,smul_mulVec,one_mulVec,Pi.add_apply,Pi.smul_apply,Pi.smul_apply,
      smul_eq_mul,smul_eq_mul,operator_action l hl,rank_unrank _ hh.1,
      matrix_entry h hz hs] at h₀
    rw [sub_mul]
    refine Eq.trans ?_ (eq_sub_of_add_eq h₀)
    refine Finset.sum_congr rfl fun j hj => ?_
    rw [hm i hi j (Finset.mem_range.mp hj),Int.cast_sub,Int.cast_natCast,Int.cast_natCast]
    by_cases hj' : (P j).cancel = 0
    · simp [kept,hc,hj']
    · rw [(forced hr hs j (Finset.mem_range.mp hj)).2 hj',mul_zero,mul_zero]
  · simp [kept,hc,hh.2 hc]

theorem equation (h : D.Covered F 0 (3^n)) (hz : Charged 0 v) (hs : Agrees p v)
    (hl : valid l) (hr : D.fixed F p.key P = true) (hm : D.MatchesPage l p.key P)
    (hg : ValidRows D.dim s P)
    (he : Eigen (operator l + (s:ℂ) • (1 : Op (Fin n))) t v) (i : Fin D.dim) :
    ∑ j : Fin D.dim, (coeff s P i j:ℂ) * D.sample v j =
      (P i).weight * (t:ℂ) * D.sample v i := by
  have h₁ := act_sample h hz hs hl hr hm he i.isLt
  let f (j : ℕ) := (coeff s P i j:ℂ) * D.sample v j
  rw [show (∑ j : Fin D.dim, f j.val) = ∑ j ∈ Finset.range D.dim, f j from
      Fin.sum_univ_eq_sum_range f D.dim]
  simp only [f,coeff_eq hg i.isLt,Int.cast_mul,Int.cast_add,Int.cast_sub,Int.cast_natCast,
    apply_ite Int.cast,Int.cast_zero,mul_assoc,add_mul,ite_mul,zero_mul,Finset.sum_add_distrib,
    Finset.sum_ite_eq,Finset.mem_range,ite_eq_left i.isLt,← Finset.mul_sum,h₁]
  ring

end Tile.Atlas
end Nematic
