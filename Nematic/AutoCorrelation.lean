module

public import Nematic.Ledger

/-!
# A posteriori sum-of-squares checks for two-dimensional Fourier polynomials
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace Nematic


namespace Ledger
open Spectral

def site (p : ℕ) : Cell := ((p/32:ℕ),(p%32:ℕ))
def pos (p : ℕ) : Cell := site p - (16,16)

def safe (p : ℕ) : Bool := (p/32 < 16 && p%32 < 16)
def inside (l : Row) : Bool := l.all fun z => safe z.1

def turn (l : Row) : Row := l.map fun z => (528-z.1,z.2)

def shifted (i : ℕ) (w : ℤ) (l : Row) : Row := l.map fun z => (i+z.1,w*z.2)
def product (l r : Row) : Row := l.flatMap fun z => shifted z.1 z.2 r

theorem pos_sub {i j : ℕ} (hi : safe i) (hj : safe j) :
    pos (i+(528-j)) = site i - site j := by
  simp [safe] at hi hj
  ext <;> simp [site,pos] <;> omega

theorem code_shifted (b : ℤ) (i : ℕ) (w : ℤ) (l : Row) :
    code b (shifted i w l) = w * b^i * code b l := by
  induction l with
  | nil => simp [shifted,code]
  | cons z l ih =>
    rcases z with ⟨j,z⟩
    rw [show shifted i w ((j,z)::l) = (i+j,w*z)::shifted i w l by rfl,
      code_cons,code_cons,ih,pow_add]
    ring

theorem size_shifted (i : ℕ) (w : ℤ) (l : Row) :
    size (shifted i w l) = |w| * size l := by
  induction l with
  | nil => simp [shifted,size]
  | cons z l ih =>
    rcases z with ⟨j,z⟩
    rw [show shifted i w ((j,z)::l) = (i+j,w*z)::shifted i w l by rfl,
      size_cons,size_cons,ih,abs_mul,mul_add]

@[simp] theorem code_append (b : ℤ) (l r : Row) : code b (l ++ r) = code b l + code b r := by
  simp [code]

@[simp] theorem size_append (l r : Row) : size (l ++ r) = size l + size r := by simp [size]
@[simp] theorem value_append (f : ℕ → ℝ) (l r : Row) :
    value f (l ++ r) = value f l + value f r := by simp [value]

theorem prod_cons (i : ℕ) (w : ℤ) (l r : Row) :
    product ((i,w)::l) r = shifted i w r ++ product l r := by simp [product]

theorem code_product (b : ℤ) (l r : Row) : code b (product l r) = code b l * code b r := by
  induction l with
  | nil => simp [product,code]
  | cons z l ih =>
    rcases z with ⟨i,w⟩
    rw [prod_cons,code_append,code_shifted,ih,code_cons,add_mul]

theorem size_product (l r : Row) : size (product l r) = size l * size r := by
  induction l with
  | nil => simp [product,size]
  | cons z l ih =>
    rcases z with ⟨i,w⟩
    rw [prod_cons,size_append,size_shifted,ih,size_cons,add_mul]

def tone (k : Zone) (p : ℕ) := cs (pos p) k
def realPart (k : Zone) (p : ℕ) := cs (site p) k
def imagPart (k : Zone) (p : ℕ) := sn (site p) k

theorem row_value (k : Zone) {i : ℕ} (hi : safe i) (w : ℤ) {l : Row} (hl : inside l) :
    value (tone k) (shifted i w (turn l)) =
      w * (realPart k i * value (realPart k) l + imagPart k i * value (imagPart k) l) := by
  induction l with
  | nil => simp [value,turn,shifted]
  | cons z l ih =>
    rcases z with ⟨j,x⟩
    have hj : safe j ∧ inside l := by simpa [inside] using hl
    rw [show shifted i w (turn ((j,x)::l)) =
      (i+(528-j),w*x)::shifted i w (turn l) from rfl,value_cons,ih hj.2,value_cons,value_cons,
      Int.cast_mul,show tone k (i+(528-j)) = realPart k i * realPart k j +
        imagPart k i * imagPart k j by rw [tone,pos_sub hi hj.1,cs_sub]; rfl]
    ring

theorem pair_value (k : Zone) {l r : Row} (hl : inside l) (hr : inside r) :
    value (tone k) (product l (turn r)) =
      value (realPart k) l * value (realPart k) r + value (imagPart k) l * value (imagPart k) r := by
  induction l with
  | nil => simp [product,value]
  | cons z l ih =>
    rcases z with ⟨j,x⟩
    have hj : safe j ∧ inside l := by simpa [inside] using hl
    rw [prod_cons,value_append,row_value k hj.1 _ hr,ih hj.2,value_cons,value_cons]
    ring

def squares (t : List Row) : Row := t.flatMap fun l => product l (turn l)
def bill (t : List Row) : ℤ := (t.map fun l => size l ^ 2).sum
def mapped (b : ℤ) (t : List Row) : ℤ := (t.map fun l => code b l * code b (turn l)).sum

theorem squares_code (t : List Row) (b : ℤ) : code b (squares t) = mapped b t := by
  induction t with
  | nil => simp [squares,code,mapped]
  | cons l t ih =>
    rw [show squares (l::t) = product l (turn l) ++ squares t by simp [squares],
      code_append,code_product,ih]
    simp [mapped]

theorem squares_size (t : List Row) : size (squares t) = bill t := by
  induction t with
  | nil => simp [squares,size,bill]
  | cons l t ih =>
    rw [show squares (l::t) = product l (turn l) ++ squares t by simp [squares],
      size_append,size_product,ih,show size (turn l) = size l by simp [size,turn,Function.comp_def]]
    simp [bill,sq]

theorem squares_nn (t : List Row) (h : t.all inside) (k : Zone) :
    0 ≤ value (tone k) (squares t) := by
  induction t with
  | nil => simp [squares,value]
  | cons l t ih =>
    simp only [List.all_cons,Bool.and_eq_true] at h
    obtain ⟨hl,ht⟩ := h
    rw [show squares (l::t) = product l (turn l) ++ squares t by simp [squares],
      value_append,pair_value k hl hl]
    exact add_nonneg (add_nonneg (mul_self_nonneg _) (mul_self_nonneg _)) (ih ht)

end Ledger
end Nematic
