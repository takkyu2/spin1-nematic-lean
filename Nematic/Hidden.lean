module

public import Nematic.Local

/-!
# Real Gram kernels for finite strips and their hidden boundary
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace Nematic


namespace Strip

variable {D X Y ι : Type}

abbrev Column := Config C
abbrev Flow (D : Type) := D → Column → D → D → Column → D → ℝ
abbrev Pairing (D X : Type) := D → Config X → D → Config X → ℝ

def Positive (A : Pairing D X) : Prop :=
  ∃ (ι : Type) (_ : Fintype ι) (v : ι → D → Config X → ℝ),
    ∀ a s b t, A a s b t = ∑ i, v i a s * v i b t

def Kraus (K : Flow D) : Prop :=
  ∃ (ι : Type) (_ : Fintype ι) (v : ι → D → Column → D → ℝ),
    ∀ a s b c t d, K a s b c t d = ∑ i, v i a s b * v i c t d

def join {α β : Type} (s : Config α) (t : Config β) : Config (α ⊕ β) := Sum.elim s t
def sides (X Y : Type) : Config (X ⊕ Y) ≃ Config X × Config Y where
  toFun σ := (σ ∘ Sum.inl,σ ∘ Sum.inr)
  invFun x := join x.1 x.2
  left_inv σ := by ext z; cases z <;> rfl
  right_inv _ := rfl

theorem sum_sides [Fintype X] [Fintype Y] {M : Type} [AddCommMonoid M]
    (f : Config (X ⊕ Y) → M) :
    ∑ σ, f σ = ∑ s, ∑ t, f (join s t) := by
  rw [← (sides X Y).symm.sum_comp,Fintype.sum_prod_type]
  rfl

variable [Fintype D]

def attach (A : Pairing D X) (K : Flow D) : Pairing D (X ⊕ C) :=
  fun b s d t => ∑ a, ∑ c,
    A a (s ∘ Sum.inl) c (t ∘ Sum.inl) * K a (s ∘ Sum.inr) b c (t ∘ Sum.inr) d

theorem Positive.attach {A : Pairing D X} {K : Flow D} (hA : Positive A) (hK : Kraus K) :
    Positive (Strip.attach A K) := by
  obtain ⟨ι,_,u,hu⟩ := hA
  obtain ⟨κ,_,v,hv⟩ := hK
  refine ⟨ι × κ,inferInstance,fun i b s =>
    ∑ a, u i.1 a (s ∘ Sum.inl) * v i.2 a (s ∘ Sum.inr) b,?_⟩
  intro b s d t
  simp only [Strip.attach,hu,hv,Fintype.sum_prod_type, Finset.sum_mul_sum]
  simp_rw [Finset.sum_comm (s:=(Finset.univ : Finset D)) (t:=(Finset.univ : Finset ι))]
  simp_rw [Finset.sum_comm (s:=(Finset.univ : Finset D)) (t:=(Finset.univ : Finset κ))]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ =>
    Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

variable [Fintype X]

def read (A : Pairing D X) (w : Word X) (a b : D) : ℂ :=
  ∑ σ, ∑ τ, (A a σ b τ:ℂ) * wordOp w σ τ

def finish (A : Pairing D X) : Table X := fun w => ∑ a, read A w a a

omit [Fintype D] in
theorem read_empty (A : Pairing D X) (a b : D) :
    read A [] a b = ((∑ s, A a s b s : ℝ):ℂ) := by
  simp [read,wordOp,Matrix.one_apply]

theorem Positive.rep {A : Pairing D X} (h : Positive A) : Rep (finish A) := by
  obtain ⟨ι,_,v,hv⟩ := h
  convert rep_family (fun z : D × ι => fun σ => (v z.2 z.1 σ:ℂ)) using 1
  funext w
  rw [family_apply,Fintype.sum_prod_type]
  simp only [finish,read,hv,Complex.ofReal_sum,Complex.ofReal_mul,Finset.sum_mul,
    ev,Complex.conj_ofReal,Matrix.mulVec,dotProduct,Finset.mul_sum]
  simp_rw [Finset.sum_comm (s:=(Finset.univ : Finset (Config X))) (t:=(Finset.univ : Finset ι))]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ =>
    Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

end Strip
end Nematic
