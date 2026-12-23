module

public import Nematic.ScoreRows

/-!
# Parity transforms using shifts and signed additions
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace Nematic


namespace Tile.Code
open Gram Ledger


/-- Extend across one parity bit without multiplying by a packed integer. -/
def double (w : ℤ) (b : Bool) (k : ℕ) : ℤ :=
  if b then w - up w k else w + up w k

def polarityAt (b : Bool) : ℤ := if b then -1 else 1

theorem double_eq (w : ℤ) (b : Bool) (k : ℕ) :
    double w b k = w * (1 + polarityAt b * 2^k) := by
  cases b <;> simp [double,polarityAt,up_eq] <;> ring

theorem expansion (m u : ℕ) :
    let t := (2:ℤ)^(56*m)
    let a := (1+polarityAt (u.testBit 0)*t)*(1+polarityAt (u.testBit 1)*t^2)
    stamp m 4 u = a ∧ stamp m 8 u = a*(1+polarityAt (u.testBit 2)*t^4) := by
  simp only [stamp,Blocks.isum,up_eq,sign,factor,polarityAt,
    show (0:ℕ).testBit 0 = false by decide,
    show (0:ℕ).testBit 1 = false by decide,
    show (0:ℕ).testBit 2 = false by decide,
    show (1:ℕ).testBit 0 = true by decide,
    show (1:ℕ).testBit 1 = false by decide,
    show (1:ℕ).testBit 2 = false by decide,
    show (2:ℕ).testBit 0 = false by decide,
    show (2:ℕ).testBit 1 = true by decide,
    show (2:ℕ).testBit 2 = false by decide,
    show (3:ℕ).testBit 0 = true by decide,
    show (3:ℕ).testBit 1 = true by decide,
    show (3:ℕ).testBit 2 = false by decide,
    show (4:ℕ).testBit 0 = false by decide,
    show (4:ℕ).testBit 1 = false by decide,
    show (4:ℕ).testBit 2 = true by decide,
    show (5:ℕ).testBit 0 = true by decide,
    show (5:ℕ).testBit 1 = false by decide,
    show (5:ℕ).testBit 2 = true by decide,
    show (6:ℕ).testBit 0 = false by decide,
    show (6:ℕ).testBit 1 = true by decide,
    show (6:ℕ).testBit 2 = true by decide,
    show (7:ℕ).testBit 0 = true by decide,
    show (7:ℕ).testBit 1 = true by decide,
    show (7:ℕ).testBit 2 = true by decide,
    Bool.false_and,Bool.true_and,Bool.false_eq_true,↓reduceIte,pow_mul (2:ℤ) (56*m)]
  constructor <;> ring

def broadcast (m r u : ℕ) (w : ℤ) : ℤ :=
  let k := 56*m
  let a := double (double w (u.testBit 0) k) (u.testBit 1) (k*2)
  if r == 8 then double a (u.testBit 2) (k*4)
  else if r == 4 then a else w * stamp m r u

theorem broadcast_eq (m r u : ℕ) (w : ℤ) : broadcast m r u w = w * stamp m r u := by
  obtain ⟨h4,h8⟩ := expansion m u
  by_cases hr : r = 8
  · subst r
    simp only [broadcast,beq_self_eq_true,↓reduceIte,double_eq,h8,pow_mul (2:ℤ) (56*m),mul_assoc (G := ℤ)]
  by_cases h : r = 4
  · subst r
    simp [broadcast,double_eq,h4,pow_mul (2:ℤ) (56*m),mul_assoc (G := ℤ)]
  simp [broadcast,hr,h]

def readPage (m r : ℕ) (book : ℕ → Page) (i : ℕ) :=
  Blocks.isum (fun q => up ((slots m (book q i).raw:ℤ) - ↑(ones m <<< 55)) (56*m*q)) r

theorem readPage_eq (m r : ℕ) (book : ℕ → Page) (i : ℕ) :
    readPage m r book i = record m r book i := by
  have h : ((ones m <<< 55:ℕ):ℤ) = (shiftBias:ℤ) * ones m := by
    rw [Nat.shiftLeft_eq,Nat.cast_mul,Nat.cast_pow,mul_comm]
    norm_num [shiftBias]
  simp only [readPage,h,record]

def fee (m r a : ℕ) (w : ℤ) : ℤ :=
  if a = 0 then 0 else up (broadcast m r (Atlas.mask a) w) (56*Atlas.idx a)

theorem fee_eq (m r a : ℕ) (w : ℤ) : fee m r a w = w * symbol m r a := by
  by_cases h : a = 0
  · simp [h,fee,symbol]
  · simp only [fee,h,↓reduceIte,broadcast_eq,up_eq,symbol,mul_assoc]

def speed (D : Atlas) (n r : ℕ) : Row → ℤ × ℤ
  | [] => (0,0)
  | (t,w)::l => addPair (|w|,fee D.dim r (D.lookup n t) w) (speed D n r l)

theorem speed_eq (D : Atlas) (n r : ℕ) (l : Row) : speed D n r l = costs D n r l := by
  induction l with
  | nil => rfl
  | cons z l ih =>
    rcases z with ⟨t,w⟩
    rw [speed,fee_eq,ih,costs]

variable {n : ℕ}

def fold (D : Atlas) (h s : ℕ) : Deck n → ℤ × ℤ
  | [] => (0,0)
  | P::l => addPair (speed D n h (P.targets s)) (fold D h s l)

theorem fold_eq (D : Atlas) (h s : ℕ) (l : Deck n) : fold D h s l = budget D h s l := by
  induction l with
  | nil => rfl
  | cons P l ih => rw [fold,ih,speed_eq,budget]

def test (D : Atlas) (h : ℕ) (l : Deck n) (book : ℕ → Page) (a k : ℕ) : Bool :=
  every (fun i =>
    let p := fold D h (D.rep (a+i)) l
    decide (p.1 < shiftBias) && p.2 == readPage D.dim h book (a+i)) k

theorem certify {D : Atlas} {h a k : ℕ} {l : Deck n} {book : ℕ → Page}
    (ht : test D h l book a k = true) : Part D h l book a (a+k) := by
  apply portion
  simpa only [test,fold_eq,readPage_eq,validPart,equalRow] using ht

end Tile.Code
end Nematic
