module

public import Nematic.TileSigns
public import Nematic.GramRegions

/-!
# Joint parities and representatives of ternary spin configurations
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace Nematic


namespace Tile
open Angular Digits

variable {n : ℕ} {F : Frame n} {v : Wave (Fin n)}

def Frame.count (F : Frame n) : ℕ := if F.useX then 8 else 4

def serial (a b c : Bool) : ℕ :=
  (if a then 4 else 0) + (if b then 2 else 0) + (if c then 1 else 0)

theorem key_bits : ∀ a b c : Bool, (serial a b c).testBit 2 = a ∧
    (serial a b c).testBit 1 = b ∧ (serial a b c).testBit 0 = c := by decide +kernel

def Parity.key (p : Parity F) := serial p.a p.b p.c

theorem Parity.bound (p : Parity F) : p.key < F.count := by
  rcases p with ⟨a,b,c,h⟩
  cases he : F.useX
  · have ha := h he
    cases b <;> cases c <;> simp [Frame.count,he,key,serial,ha]
  · cases a <;> cases b <;> cases c <;> simp [Frame.count,he,key,serial]

def moved (F : Frame n) (u : ℕ) (σ : Config (Fin n)) :=
  let v := if u.testBit 2 then F.x.motion σ else σ
  let w := if u.testBit 1 then F.y.motion v else v
  if u.testBit 0 then invert n w else w

def factor (q u k : ℕ) : ℤ :=
  if q.testBit k && u.testBit k then -1 else 1

def sign (q u : ℕ) := factor q u 0 * (factor q u 1 * factor q u 2)

theorem unit_sign (q u : ℕ) : |sign q u| = 1 := by
  have h (k) : |factor q u k| = 1 := by rw [factor]; split <;> simp
  simp only [sign,abs_mul,h,mul_one]

theorem moves {p : Parity F} (h : Agrees p v) (u : ℕ) (σ : Config (Fin n)) :
    v (moved F u σ) = sign p.key u * v σ := by
  have hm (b : Bool) (e : Motion n) (s : Config (Fin n)) (k : ℕ)
      (hk : p.key.testBit k = b) (he : Signed e b v) :
      v (if u.testBit k then e s else s) = factor p.key u k * v s := by
    cases hu : u.testBit k <;> cases b <;> simp [factor,hk,hu,he s,polarity]
  have ha : p.key.testBit 2 = p.a := (key_bits _ _ _).1
  have hb : p.key.testBit 1 = p.b := (key_bits _ _ _).2.1
  have hc : p.key.testBit 0 = p.c := (key_bits _ _ _).2.2
  simp only [moved,hm p.c _ _ _ hc h.2.2,hm p.b _ _ _ hb h.2.1,hm p.a _ _ _ ha h.1,
    sign,Int.cast_mul,mul_assoc]

def total (f : Fin n → ℕ) : ℕ → ℕ
  | 0 => 0
  | i+1 => total f i + if h : i < n then f ⟨i,h⟩ else 0

theorem total_eq (f : Fin n → ℕ) : total f n = ∑ i, f i := by
  let g (i : ℕ) : ℕ := if h : i < n then f ⟨i,h⟩ else 0
  have h (k : ℕ) : total f k = ∑ i ∈ Finset.range k, g i := by
    induction k <;> simp [total,Finset.sum_range_succ,g, *]
  rw [h,← Fin.sum_univ_eq_sum_range]
  exact Finset.sum_congr rfl fun i _ => dite_eq_left i.isLt

def number (σ : Config (Fin n)) := total (fun i => (σ i).val * 3^i.val) n

theorem number_eq (σ : Config (Fin n)) : number σ = rank σ := total_eq _

def countSpin (σ : Config (Fin n)) := total (fun i => (σ i).val) n

theorem neutral_iff (σ : Config (Fin n)) : level σ = 0 ↔ countSpin σ = n := by
  simp [countSpin,total_eq,level,Finset.sum_sub_distrib,sub_eq_zero,← Nat.cast_sum]

end Tile
end Nematic
