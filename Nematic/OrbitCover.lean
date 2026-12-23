module

public import Nematic.OrbitKey
public import Nematic.GramPositive

/-!
# Coverage and forced zeros in a joint parity sector
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace Nematic


namespace Tile
open Angular Digits Gram

variable {n : ℕ} {F : Frame n} {v : Wave (Fin n)} {p : Parity F}

structure Atlas where
  dim : ℕ
  rep : ℕ → ℕ
  slot : ℕ → ℕ

namespace Atlas

def idx (a : ℕ) := (a-1) / 8
def mask (a : ℕ) := (a-1) % 8

def orientation (q a : ℕ) : ℤ := if a = 0 then 0 else sign q (mask a)
def on (q a j : ℕ) : ℤ := if idx a = j then orientation q a else 0

variable (D : Atlas)

def cover (F : Frame n) (s : ℕ) : Bool :=
  let a := D.slot s
  if a == 0 then countSpin (unrank n s) != n
  else idx a < D.dim && number (moved F (mask a) (unrank n (D.rep (idx a)))) == s

def found (F : Frame n) (a l : ℕ) :=
  every (fun i => D.cover F (a+i)) l

def Covered (F : Frame n) (a b : ℕ) := ∀ t, a ≤ t → t < b → D.cover F t = true

theorem span {D : Atlas} {a l : ℕ} (h : D.found F a l = true) : D.Covered F a (a+l) := by
  rw [found,every_true] at h
  intro t ht hu
  simpa only [Nat.add_sub_of_le ht] using h (t-a) (by omega)

theorem combine {D : Atlas} {a b c : ℕ} (h : D.Covered F a b) (k : D.Covered F b c) :
    D.Covered F a c := by
  intro t ht hu
  exact if hl : t < b then h t ht hl else k t (le_of_not_gt hl) hu

def cancel (F : Frame n) (q : ℕ) (P : Page) (i : ℕ) : Bool :=
  let c := (P i).cancel
  D.rep i < 3^n && (c == 0 ||
    (sign q c == -1 && number (moved F c (unrank n (D.rep i))) == D.rep i))

def fixed (F : Frame n) (q : ℕ) (P : Page) := every (D.cancel F q P) D.dim

def sample (v : Wave (Fin n)) (i : ℕ) := v (unrank n (D.rep i))

theorem forced {D : Atlas} {P : Page} (h : D.fixed F p.key P = true)
    (hs : Agrees p v) (i : ℕ) (hi : i < D.dim) :
    D.rep i < 3^n ∧ ((P i).cancel ≠ 0 → D.sample v i = 0) := by
  have hh := (Gram.every_true.mp h) i hi
  simp only [cancel,Bool.and_eq_true,Bool.or_eq_true,beq_iff_eq,decide_eq_true_eq,number_eq] at hh
  refine ⟨hh.1,fun hc => ?_⟩
  obtain ⟨hm,he⟩ := hh.2.resolve_left hc
  have hv := moves hs (P i).cancel (unrank n (D.rep i))
  have ht := congrArg (unrank n) he
  rw [unrank_rank] at ht
  rw [ht,hm,Int.cast_neg,Int.cast_one,neg_one_mul] at hv
  exact neg_eq_self.mp hv.symm

theorem periodic (n s : ℕ) : unrank n (s % 3^n) = unrank n s := by
  funext i
  apply Fin.ext
  have hd : 3^i.val * 3 ∣ (3:ℕ)^n := by
    rw [← pow_succ]
    exact pow_dvd_pow _ i.isLt
  simp only [unrank,digit,← Nat.mod_mul_right_div_self,Nat.mod_mod_of_dvd _ hd]

def lookup (n s : ℕ) := D.slot (s % 3^n)

theorem evaluate {D : Atlas} (h : D.Covered F 0 (3^n)) (hz : Charged 0 v) (hs : Agrees p v)
    (s : ℕ) : v (unrank n s) = ∑ j ∈ Finset.range D.dim,
      (on p.key (D.lookup n s) j:ℂ) * D.sample v j := by
  let t := s % 3^n
  have hh := h t (Nat.zero_le _) (Nat.mod_lt _ (by positivity))
  rw [← periodic n s]
  change v (unrank n t) = ∑ j ∈ Finset.range D.dim, (on p.key (D.slot t) j:ℂ) * D.sample v j
  unfold cover at hh
  by_cases hm : D.slot t = 0
  · have hn : countSpin (unrank n t) ≠ n := by simpa [hm] using hh
    rw [hz _ (mt (neutral_iff _).mp hn)]
    simp [on,orientation,hm]
  · simp only [beq_iff_eq,hm,↓reduceIte,Bool.and_eq_true,decide_eq_true_eq,number_eq] at hh
    have he := congrArg (unrank n) hh.2
    rw [unrank_rank] at he
    rw [← he,moves hs]
    simp only [on,ite_mul,apply_ite Int.cast,Int.cast_zero,zero_mul,Finset.sum_ite_eq,
      Finset.mem_range,ite_eq_left hh.1,orientation,ite_eq_right hm,sample]

theorem some_sample {D : Atlas} (h : D.Covered F 0 (3^n)) (hz : Charged 0 v)
    (hs : Agrees p v) (hn : v ≠ 0) : ∃ j < D.dim, D.sample v j ≠ 0 := by
  by_contra! he
  apply hn
  funext σ
  have hh := evaluate h hz hs (Digits.rank σ)
  rw [Digits.unrank_rank] at hh
  rw [hh]
  exact Finset.sum_eq_zero fun j hj => by rw [he j (Finset.mem_range.mp hj),mul_zero]

end Atlas
end Tile
end Nematic
