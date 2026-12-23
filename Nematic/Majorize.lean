module

public import Nematic.AutoCorrelation

/-!
# Sign-changing Fourier tests with a certified nonnegative majorant
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace Nematic


namespace Ledger
open Spectral

def series (s : Row) : Symbol :=
  (s.map fun z => (z.2:ℝ) • cs (pos z.1)).sum

def filterPoly (d : ℤ) (s : Row) : Symbol := (d:ℝ)⁻¹ • series s

theorem series_cons (i : ℕ) (z : ℤ) (s : Row) :
    series ((i,z)::s) = (z:ℝ) • cs (pos i) + series s := by simp [series]

theorem series_eval (s : Row) (k : Zone) : series s k = value (tone k) s := by
  induction s with
  | nil => simp [series,value]
  | cons z s ih =>
    rcases z with ⟨i,x⟩
    rw [series_cons,value_cons,ContinuousMap.add_apply,ih]
    rfl

theorem series_trig (s : Row) : Trig (series s) := by
  induction s with
  | nil => simpa [series] using Trig.zero
  | cons z s ih =>
    rcases z with ⟨i,x⟩
    rw [series_cons]
    exact (Trig.scale _ (Trig.wave _)).add ih

theorem series_functional (s : Row) (S : Functional) :
    S (series s) = value (fun i => S (cs (pos i))) s := by
  induction s with
  | nil => simp [value,series]
  | cons z s ih =>
    rcases z with ⟨i,x⟩
    rw [series_cons,map_add,ih,map_smul,value_cons,smul_eq_mul]

theorem series_at_one (s : Row) : series s 1 = ((s.map Prod.snd).sum : ℤ) := by
  induction s with
  | nil => simp [series]
  | cons z s ih =>
    rcases z with ⟨i,x⟩
    rw [series_cons,ContinuousMap.add_apply,ContinuousMap.smul_apply,cs_one,ih]
    simp

theorem value_bound (k : Zone) (s : Row) : value (tone k) s ≤ size s := by
  induction s with
  | nil => simp [size,value]
  | cons z s ih =>
    rcases z with ⟨i,x⟩
    rw [value_cons,size_cons,Int.cast_add,Int.cast_abs]
    apply add_le_add _ ih
    exact (le_abs_self _).trans (by
      rw [abs_mul]
      exact mul_le_of_le_one_right (abs_nonneg _) (cs_bound _ _))

structure Majorize (b : ℤ) (p w e : Row) (c : ℤ) (t : List Row) : Prop where
  supported : t.all inside
  discrepancy : size e ≤ c
  capacity : size (p ++ e) + (size w + |c| + bill t) < b
  packed : code b (p ++ e) = code b w + c*b^528 + mapped b t

theorem Majorize.bound {b : ℤ} {p w e : Row} {c : ℤ} {t : List Row}
    (h : Majorize b p w e c t) (k : Zone) : series w k ≤ series p k := by
  let u : Row := (w ++ [(528,c)]) ++ squares t
  have h₁ : size (p ++ e) + size u < b := by
    simpa only [u,size_append,size_cons,squares_size,show size [] = 0 by rfl,add_zero] using h.capacity
  have h₂ : code b (p ++ e) = code b u := by
    simpa only [u,code_append,code_cons,squares_code,show code b [] = 0 by rfl,add_zero] using h.packed
  have hv := congr h₁ h₂ (tone k)
  have ht : tone k 528 = 1 := by
    rw [tone,show pos 528 = 0 by norm_num [site,pos],cs_zero]
    rfl
  simp only [u,value_append,value_cons,show value (tone k) [] = 0 by rfl,add_zero,ht,mul_one] at hv
  rw [series_eval,series_eval]
  have he : (size e:ℝ) ≤ c := by exact_mod_cast h.discrepancy
  linarith only [hv,he,value_bound k e,squares_nn _ h.supported k]

theorem Majorize.filter_bound {b : ℤ} {p w e : Row} {c d : ℤ} {t : List Row}
    (h : Majorize b p w e c t) (hd : 0 < d) (k : Zone) : filterPoly d w k ≤ filterPoly d p k :=
  mul_le_mul_of_nonneg_left (h.bound k) (by positivity : 0 ≤ (d:ℝ)⁻¹)

theorem filter_range {p : Row} {d : ℤ} (hd : 0 < d) (hp : ∀ k, filterPoly d [] k ≤ filterPoly d p k)
    (k : Zone) : filterPoly d p k ∈ Set.Icc (0:ℝ) ((size p:ℝ)/d) := by
  refine ⟨by simpa [filterPoly,series] using hp k,?_⟩
  rw [filterPoly,ContinuousMap.smul_apply,series_eval,smul_eq_mul,div_eq_inv_mul]
  exact mul_le_mul_of_nonneg_left (value_bound k p) (by positivity)

theorem filter_le_one {p : Row} {d : ℤ} (hd : 0 < d) (he : (p.map Prod.snd).sum ≤ d) :
    filterPoly d p 1 ≤ 1 := by
  rw [filterPoly,ContinuousMap.smul_apply,series_at_one,smul_eq_mul,← div_eq_inv_mul,
    div_le_one (by positivity)]
  exact_mod_cast he

end Ledger
end Nematic
