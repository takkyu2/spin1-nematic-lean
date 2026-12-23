module

public import Nematic.OrbitPacking

/-!
# Exact reconstruction of the compressed matrix rows from the local action
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace Nematic


namespace Tile.Code
open Gram Ledger

def addPair (p q : ℤ × ℤ) := (p.1 + q.1,p.2 + q.2)

def costs (D : Atlas) (n h : ℕ) : Row → ℤ × ℤ
  | [] => (0,0)
  | (t,w)::r => addPair (|w|,w * symbol D.dim h (D.lookup n t)) (costs D n h r)

theorem costs_eq (D : Atlas) (n h : ℕ) (l : Row) :
    costs D n h l = (Ledger.size l,encode D n h l) := by
  induction l with
  | nil => rfl
  | cons z l ih =>
    rcases z with ⟨t,w⟩
    rw [costs,ih,addPair,size_cons,encode,encode,Atlas.w_cons]

variable {n : ℕ}

def budget (D : Atlas) (h s : ℕ) : Deck n → ℤ × ℤ
  | [] => (0,0)
  | P::l => addPair (costs D n h (P.targets s)) (budget D h s l)

theorem budget_eq (D : Atlas) (h s : ℕ) (l : Deck n) :
    budget D h s l = (Ledger.size (outputRow l s), encode D n h (outputRow l s)) := by
  induction l with
  | nil => rfl
  | cons P l ih =>
    rw [budget,ih,addPair,costs_eq]
    simp [outputRow,encode,Ledger.size,Atlas.weighted]

def equalRow (D : Atlas) (h : ℕ) (l : Deck n) (book : ℕ → Page) (i : ℕ) : Bool :=
  let p := budget D h (D.rep i) l
  decide (p.1 < shiftBias) && p.2 == record D.dim h book i

def validPart (D : Atlas) (h : ℕ) (l : Deck n) (book : ℕ → Page) (a k : ℕ) : Bool :=
  every (fun i => equalRow D h l book (a+i)) k

def Part (D : Atlas) (h : ℕ) (l : Deck n) (book : ℕ → Page) (a b : ℕ) :=
  ∀ i, a ≤ i → i < b → equalRow D h l book i = true

variable {D : Atlas} {h a b c k : ℕ} {l : Deck n} {book : ℕ → Page}

theorem portion (ht : validPart D h l book a k = true) : Part D h l book a (a+k) := by
  rw [validPart,every_true] at ht
  intro i hl hu
  simpa only [Nat.add_sub_of_le hl] using ht (i-a) (by omega)

theorem parts (ht : Part D h l book a b) (hu : Part D h l book b c) :
    Part D h l book a c := by
  intro i hl hv
  exact if he : i < b then ht i hl he else hu i (le_of_not_gt he) hv

theorem pages {F : Frame n} (hc : D.Covered F 0 (3^n)) (hm : D.dim ≤ 1024)
    (ht : Part D h l book 0 D.dim) : ∀ q < h, D.MatchesPage l q (book q) := by
  intro q hq i hi
  have hh := ht i (Nat.zero_le _) hi
  simp only [equalRow,budget_eq,Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq] at hh
  exact unpack_row hc hm hh.1 hh.2 q hq

end Tile.Code
end Nematic
