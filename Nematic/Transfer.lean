module

public import Nematic.Hidden

/-!
# Tensor products on disjoint sets and the strip transfer identity
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace Nematic


namespace Strip
open Matrix

variable {X Y D : Type}

def pairWord (w : Word X) (v : Word Y) : Word (X ⊕ Y) :=
  relabel Sum.inl w ++ relabel Sum.inr v

theorem join_eq {s u : Config X} {t v : Config Y} : join s t = join u v ↔ s = u ∧ t = v :=
  ⟨fun h => Prod.mk.inj ((sides X Y).symm.injective h), by rintro ⟨rfl,rfl⟩; rfl⟩

theorem update_left (s : Config X) (t : Config Y) (x : X) (c : C) :
    @Function.update (X ⊕ Y) (fun _ => C) (Classical.typeDecidableEq _) (join s t) (.inl x) c = join (Function.update s x c) t := by
  funext i
  cases i with
  | inl y => by_cases h : y = x <;> simp [join,h]
  | inr y => simp [join]

theorem update_right (s : Config X) (t : Config Y) (x : Y) (c : C) :
    @Function.update (X ⊕ Y) (fun _ => C) (Classical.typeDecidableEq _) (join s t) (.inr x) c = join s (Function.update t x c) := by
  funext i
  cases i with
  | inr y => by_cases h : y = x <;> simp [join,h]
  | inl y => simp [join]

variable [Fintype X] [Fintype Y]

theorem word_more (x : X) (i : Ind) (w : Word X) (s t : Config X) :
    wordOp ((x,i)::w) s t =
      if s x = i.1 then wordOp w (Function.update s x i.2) t else 0 :=
  unitOp_apply x i (fun s => wordOp w s t) s

theorem word_factor (w : Word X) (v : Word Y) (s u : Config X) (t r : Config Y) :
    wordOp (pairWord w v) (join s t) (join u r) = wordOp w s u * wordOp v t r := by
  induction w generalizing s with
  | nil =>
    induction v generalizing t with
    | nil =>
      simp [pairWord,Matrix.one_apply,join_eq]
      split_ifs <;> simp_all
    | cons z v ih =>
      rcases z with ⟨y,i⟩
      erw [show pairWord ([] : Word X) ((y,i)::v) =
        (Sum.inr y,i)::pairWord [] v by rfl,word_more,update_right,ih,word_more]
      change (if t y = i.1 then _ else _) = _
      split <;> simp
  | cons z w ih =>
    rcases z with ⟨x,i⟩
    erw [show pairWord ((x,i)::w) v = (Sum.inl x,i)::pairWord w v by rfl,
      word_more,update_left,ih,word_more]
    change (if s x = i.1 then _ else _) = _
    split <;> simp

variable [Fintype D]

def flow (K : Flow D) (v : Word C) (b d a c : D) : ℂ :=
  ∑ s, ∑ t, (K a s b c t d:ℂ) * wordOp v s t

def propagate (K : Flow D) (v : Word C) (B : D → D → ℂ) (b d : D) : ℂ :=
  ∑ a, ∑ c, B a c * flow K v b d a c

theorem read_attach (A : Pairing D X) (K : Flow D) (w : Word X) (v : Word C) :
    read (attach A K) (pairWord w v) = propagate K v (read A w) := by
  funext b d
  simp only [read,propagate,flow,sum_sides,word_factor,attach,Complex.ofReal_sum,
    Complex.ofReal_mul,Finset.sum_mul,Finset.mul_sum]
  simp_rw [Finset.sum_comm (s:=(Finset.univ : Finset (Config C))) (t:=(Finset.univ : Finset D))]
  simp_rw [Finset.sum_comm (s:=(Finset.univ : Finset (Config X))) (t:=(Finset.univ : Finset D))]
  simp_rw [Finset.sum_comm (s:=(Finset.univ : Finset (Config C))) (t:=(Finset.univ : Finset D))]
  simp_rw [Finset.sum_comm (s:=(Finset.univ : Finset (Config X))) (t:=(Finset.univ : Finset D))]
  simp_rw [Finset.sum_comm (s:=(Finset.univ : Finset (Config C))) (t:=(Finset.univ : Finset (Config X)))]
  change (∑ a, ∑ c, ∑ s, ∑ t, ∑ i, ∑ j, (A a s c t:ℂ) * (K a i b c j d:ℂ) *
    (wordOp w s t * wordOp v i j)) = _
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ =>
    Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ =>
    Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

end Strip
end Nematic
