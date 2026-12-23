module

public import Nematic.CrossBound

/-!
# Two halves in the Cartesian basis

Adapted from the bond-centered reflection argument in the companion repository square-xxz-lean.
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace Nematic.Mirror


open Matrix

structure Cut (X I : Type) where
  l : I ↪ X
  r : I ↪ X
  dis : ∀ i j, l i ≠ r j
  all : ∀ x, ∃ i, x = l i ∨ x = r i

namespace Cut

variable {X I : Type} (d : Cut X I)

theorem ext_bits {a b : Config X} (h : ∀ i, a (d.l i) = b (d.l i))
    (k : ∀ i, a (d.r i) = b (d.r i)) : a = b := by
  funext x
  obtain ⟨i,rfl|rfl⟩ := d.all x
  · exact h i
  · exact k i

def join (p : Config I × Config I) (x : X) : C :=
  if h : ∃ i, x = d.l i then p.1 h.choose else
    if h' : ∃ i, x = d.r i then p.2 h'.choose else 0

@[simp] theorem join_l (p : Config I × Config I) (i) : d.join p (d.l i) = p.1 i := by
  unfold join
  rw [dite_eq_left (show ∃ j, d.l i = d.l j from ⟨i,rfl⟩)]
  exact congrArg p.1 (d.l.injective (Exists.choose_spec (show ∃ j, d.l i = d.l j from ⟨i,rfl⟩)).symm)

@[simp] theorem join_r (p : Config I × Config I) (i) : d.join p (d.r i) = p.2 i := by
  unfold join
  rw [dite_eq_right (show ¬∃ j, d.r i = d.l j from fun ⟨j,h⟩ => d.dis _ _ h.symm),
    dite_eq_left (show ∃ j, d.r i = d.r j from ⟨i,rfl⟩)]
  exact congrArg p.2 (d.r.injective (Exists.choose_spec (show ∃ j, d.r i = d.r j from ⟨i,rfl⟩)).symm)

def bits : (Config I × Config I) ≃ Config X where
  toFun := d.join
  invFun a := (a ∘ d.l,a ∘ d.r)
  left_inv := by intro p; apply Prod.ext <;> funext i <;> simp
  right_inv := by intro p; apply d.ext_bits <;> simp

theorem update_l (a b : Config I) (i : I) (q : C) :
    Function.update (d.join (a,b)) (d.l i) q = d.join (Function.update a i q,b) := by
  apply d.ext_bits
  · intro j
    by_cases h : j = i <;> simp [h]
  · intro j
    simp [Function.update_of_ne (d.dis i j).symm]

theorem update_r (a b : Config I) (i : I) (q : C) :
    Function.update (d.join (a,b)) (d.r i) q = d.join (a,Function.update b i q) := by
  apply d.ext_bits
  · intro j
    simp [Function.update_of_ne (d.dis j i)]
  · intro j
    by_cases h : j = i <;> simp [h]

def pack (ψ : Wave X) : Op I := Matrix.of fun a b => ψ (d.join (a,b))
def unpack (A : Op I) : Wave X := fun σ => A (d.bits.symm σ).1 (d.bits.symm σ).2

@[simp] theorem pack_unpack (A : Op I) : d.pack (d.unpack A) = A := by
  ext a b
  change A (d.bits.symm (d.bits (a,b))).1 (d.bits.symm (d.bits (a,b))).2 = _
  simp

variable [Fintype X] [Fintype I]

theorem pairing (ψ φ : Wave X) :
    ∑ σ, conj (ψ σ) * φ σ = (d.pack φ * (d.pack ψ)ᴴ).trace := by
  rw [← Equiv.sum_comp d.bits (fun σ => conj (ψ σ) * φ σ),Fintype.sum_prod_type]
  simp only [Matrix.trace,diag_apply,Matrix.mul_apply,conjTranspose_apply,Complex.star_def]
  exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => mul_comm _ _

theorem mass_pack (ψ : Wave X) : mass ψ = cross (d.pack ψ) 1 1 := by
  have he := d.pairing ψ ψ
  have ht := ev_one ψ
  simp only [ev,one_mulVec] at ht
  rw [ht] at he
  simp only [cross,one_mul,conjTranspose_one,mul_one,← he,Complex.ofReal_re]

def Acting (F : Op X) (A B : Op I) : Prop :=
  ∀ ψ, d.pack (F *ᵥ ψ) = A * d.pack ψ * Bᴴ

variable {d} {F G : Op X} {A B C D : Op I}

theorem Acting.ev (ha : d.Acting F A B) (ψ : Wave X) :
    (Nematic.ev ψ F).re = cross (d.pack ψ) A B := by
  rw [Nematic.ev,d.pairing,ha,cross]

theorem Acting.mul (ha : d.Acting F A B) (hb : d.Acting G C D) :
    d.Acting (F * G) (A * C) (B * D) := by
  intro ψ
  rw [← mulVec_mulVec,ha,hb,conjTranspose_mul]
  simp only [Matrix.mul_assoc]

end Cut

end Nematic.Mirror
