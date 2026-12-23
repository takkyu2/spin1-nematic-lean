module

public import Nematic.GramKernel

/-!
# Covering the lower triangle by small kernel checks
-/

@[expose] public section
namespace Nematic


namespace Gram

variable {m s : Nat} {P : Page} {a b c d e f : Nat}

theorem every_true {p : Nat → Bool} {k : Nat} :
    every p k = true ↔ ∀ i < k, p i = true := by
  induction k <;> simp only [every,Nat.forall_lt_succ_right,Bool.and_eq_true, *]
  simp


def Rectangle (m s : Nat) (P : Page) (a b c d : Nat) :=
  ∀ i, a ≤ i → i < b → ∀ j, c ≤ j → j < d → ok m s P i j = true

def Corner (m s : Nat) (P : Page) (a b : Nat) :=
  ∀ i, a ≤ i → i < b → ∀ j, a ≤ j → j ≤ i → ok m s P i j = true

theorem rect (h : bandOK m s P a b c d = true) : Rectangle m s P a (a+b) c (c+d) := by
  simp only [bandOK,every_true] at h
  intro i hi hi' j hj hj'
  simpa only [Nat.add_sub_of_le hi,Nat.add_sub_of_le hj] using
    h (i-a) (by omega) (j-c) (by omega)

theorem tri (h : cornerOK m s P a b = true) : Corner m s P a (a+b) := by
  simp only [cornerOK,every_true] at h
  intro i hi hi' j hj hj'
  simpa only [Nat.add_sub_of_le hi,Nat.add_sub_of_le hj] using
    h (i-a) (by omega) (j-a) (by omega)

theorem beside (l : Rectangle m s P a b c d) (r : Rectangle m s P a b d e) :
    Rectangle m s P a b c e := by
  intro i hi hu j hj hv
  exact if ht : j < d then l i hi hu j hj ht else r i hi hu j (Nat.le_of_not_gt ht) hv

theorem stack (l : Rectangle m s P a b d e) (r : Rectangle m s P b c d e) :
    Rectangle m s P a c d e := by
  intro i hi hu
  exact if ht : i < b then l i hi ht else r i (Nat.le_of_not_gt ht) hu

theorem join (l : Corner m s P a b) (r : Corner m s P b c) (h : Rectangle m s P b c a b) :
    Corner m s P a c := by
  intro i hi hu j hj hv
  by_cases ht : i < b
  · exact l i hi ht j hj hv
  by_cases ht' : j < b
  · exact h i (Nat.le_of_not_gt ht) hu j hj ht'
  exact r i (Nat.le_of_not_gt ht) hu j (Nat.le_of_not_gt ht') hv

structure ValidRows (m s : Nat) (P : Page) : Prop where
  small : m ≤ 1024
  mass : weights m P = true
  full : Corner m s P 0 m

end Gram
end Nematic
