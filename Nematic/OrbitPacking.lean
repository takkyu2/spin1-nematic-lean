module

public import Nematic.RectCode

/-!
# Packed extraction across all joint parities at once
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace Nematic


namespace Tile.Code
open Finset Gram Atlas

def stamp (m r u : ℕ) := Blocks.isum (fun q => up (sign q u) (56*m*q)) r

def symbol (m r a : ℕ) : ℤ :=
  if a = 0 then 0 else up (stamp m r (Atlas.mask a)) (56*idx a)

def record (m r : ℕ) (book : ℕ → Page) (i : ℕ) :=
  Blocks.isum (fun q => up ((slots m (book q i).raw:ℤ) - shiftBias * (ones m:ℤ)) (56*m*q)) r

def raw (P : Page) (i j : ℕ) : ℤ := rawDigit P i j - (shiftBias:ℤ)

theorem raw_bound (P : Page) (i j : ℕ) : - (shiftBias:ℤ) ≤ raw P i j ∧ raw P i j < shiftBias := by
  have h : rawDigit P i j < 72057594037927936 := by
    rw [rawDigit,show 72057594037927935 = (2:ℕ)^56-1 by decide,
      Nat.and_two_pow_sub_one_eq_mod]
    exact Nat.mod_lt _ (by decide)
  unfold raw shiftBias
  omega

theorem raw_eq (P : Page) (i j : ℕ) : rawDigit P i j = ((P i).raw >>> (56*j)) % (2^56) := by
  rw [rawDigit,show 72057594037927935 = (2:ℕ)^56-1 by decide,Nat.and_two_pow_sub_one_eq_mod]

theorem record_eq {m : ℕ} (hm : m ≤ 1024) (r : ℕ) (book : ℕ → Page) (i : ℕ) :
    record m r book i = rect B r m (fun q => raw (book q) i) := by
  rw [record,Blocks.isum_eq,rect,group]
  refine sum_congr rfl fun q _ => ?_
  simp only [up_eq,slots_eq,ones_eq hm,group,B,raw,raw_eq,pow_mul,
    Finset.mul_sum,Finset.sum_sub_distrib,sub_mul,one_mul,mul_assoc]

theorem symbol_eq {m a : ℕ} (h : a ≠ 0 → idx a < m) (r : ℕ) :
    symbol m r a = rect B r m (fun q => on q a) := by
  by_cases ha : a = 0
  · simp [symbol,ha,rect,group,on,orientation]
  have hi := h ha
  rw [symbol,ite_eq_right ha,up_eq,stamp,Blocks.isum_eq,Finset.sum_mul,rect,group]
  refine sum_congr rfl fun q _ => ?_
  simp only [group,on,orientation,ite_eq_right ha,ite_mul,zero_mul,Finset.sum_ite_eq,
    mem_range,ite_eq_left hi,up_eq,B,pow_mul]
  ring

variable {n : ℕ} {D : Atlas} {F : Frame n}

theorem lookup_bound (h : D.Covered F 0 (3^n)) (t : ℕ) (h₀ : D.lookup n t ≠ 0) :
    idx (D.lookup n t) < D.dim := by
  have hh := h (t % 3^n) (Nat.zero_le _) (Nat.mod_lt _ (by positivity))
  unfold Atlas.lookup at h₀
  simp only [Atlas.cover,beq_iff_eq,h₀,↓reduceIte,Bool.and_eq_true,decide_eq_true_eq] at hh
  exact hh.1

def encode (D : Atlas) (n r : ℕ) (l : Ledger.Row) :=
  weighted (fun t => symbol D.dim r (D.lookup n t)) l

theorem encode_eq (h : D.Covered F 0 (3^n)) (r : ℕ) (l : Ledger.Row) :
    encode D n r l = rect B r D.dim (fun q => D.computed n q l) := by
  induction l with
  | nil => simp [encode,rect,group,computed,weighted]
  | cons z l ih =>
    rcases z with ⟨t,w⟩
    rw [encode,w_cons,symbol_eq (lookup_bound h t),← encode,ih]
    simp only [rect,group,computed,w_cons,add_mul,Finset.sum_add_distrib,Finset.mul_sum,mul_assoc]
    simp only [← Finset.mul_sum,mul_assoc]

theorem unpack_row (h : D.Covered F 0 (3^n)) (hm : D.dim ≤ 1024)
    {r i : ℕ} {l : Ledger.Row} {book : ℕ → Page}
    (hb : Ledger.size l < shiftBias) (hc : encode D n r l = record D.dim r book i) :
    ∀ q < r, ∀ j < D.dim, D.computed n q l j = raw (book q) i j := by
  rw [encode_eq h,record_eq hm] at hc
  refine unique (by decide : 0 < B) ?_ hc
  intro q _ j _
  have hu := (D.computed_bound n q l j).trans_lt hb
  have ht := raw_bound (book q) i j
  rw [abs_lt] at hu ⊢
  unfold B
  unfold shiftBias at hu ht
  omega

end Tile.Code
end Nematic
