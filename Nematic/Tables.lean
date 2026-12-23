module

public import Nematic.Blocks
public import Nematic.Trial

/-!
# Exact marginal tests for an eleven-dimensional auxiliary system
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace Nematic


namespace Strip.Check
open Blocks

abbrev Aux := Fin 11

def asCol : (C × C × C) ≃ Column where
  toFun p i := if i=0 then p.1 else if i=1 then p.2.1 else p.2.2
  invFun s := (s 0,s 1,s 2)
  left_inv _ := by simp
  right_inv s := by funext i; fin_cases i <;> rfl

def aux := fin 11
def spin := fin 3
def ind := spin.prod spin
def col := (spin.prod ind).rename asCol

def isZero (s : Column) := s 0 == 0 && s 1 == 0 && s 2 == 0

theorem zero_iff (s : Column) : isZero s = true ↔ s = 0 := by
  simp only [isZero,Bool.and_eq_true,beq_iff_eq]
  constructor
  · rintro ⟨⟨h,k⟩,l⟩; funext i; fin_cases i <;> assumption
  · rintro rfl; exact ⟨⟨rfl,rfl⟩,rfl⟩

structure Results where
  left : C → Ind → Aux → Aux → ℤ
  right : C → Ind → Aux → Aux → ℤ
  column : Column → Column → ℤ
  along : C → IntPair

variable (A : Input Aux) (P : Results)

def trace : Bool := test (aux.prod col) aux 192
  (fun p i => A.T i p.2 p.1) (fun p i => A.T i p.2 p.1)
  (fun i j => (if i=j then A.N else 0) - A.R i j)

def stationary : Bool := test (aux.prod col) aux 192
  (fun p i => A.p p.1 * A.T p.1 p.2 i) (fun p i => A.T p.1 p.2 i)
  (fun i j => (if i=j then A.N * A.p i else 0) - A.Z i j)

def middle : Bool := test (aux.prod aux) col 192
  (fun p s => A.p p.1 * A.T p.1 s p.2) (fun p s => A.T p.1 s p.2)
  P.column

def enter (j : C) (x : Ind) : Bool := test (col.prod aux) aux 192
  (fun p i => if p.1 j = x.1 then A.p p.2 * A.T p.2 p.1 i else 0)
  (fun p i => if p.1 j = x.1 then A.T p.2 (Function.update p.1 j x.2) i else 0)
  (P.left j x)

def leave (j : C) (x : Ind) : Bool := test (col.prod aux) aux 192
  (fun p i => if p.1 j = x.1 then A.T i p.1 p.2 else 0)
  (fun p i => if p.1 j = x.1 then A.T i (Function.update p.1 j x.2) p.2 else 0)
  (P.right j x)

def L (j : C) (x : Ind) (i k : Aux) := P.left j x i k + if x=(0,0) then A.Z i k else 0
def R (j : C) (x : Ind) (i k : Aux) := P.right j x i k + if x=(0,0) then A.R i k else 0

def hor (j : C) : Bool := test (aux.prod aux) ind 320
  (fun p x => L A P j x p.1 p.2) (fun p x => R A P j x p.1 p.2) (P.along j)

def corrected (s t : Column) := P.column s t + if isZero s && isZero t then A.q else 0

def sheet : Sheet where
  site j x := aux.total (fun b => L A P j x b b) * A.N
  vert j x y := col.total (fun s =>
    let t := Function.update s j x.2
    if s j=x.1 ∧ t 1=y.1 then corrected A P s (Function.update t 1 y.2) else 0) * A.N
  hor := P.along

theorem input (hm : 0 < A.M) (hn : 0 < A.N) (hp : ∀ a, 0 ≤ A.p a)
    (ht : aux.total A.p = A.M)
    (hr : ∀ a b, A.R a b = A.R b a) (hdr : ∀ a, aux.total (fun b => |A.R a b|) ≤ 2*A.R a a)
    (hz : ∀ a b, A.Z a b = A.Z b a) (hdz : ∀ a, aux.total (fun b => |A.Z a b|) ≤ 2*A.Z a a)
    (hq : 0 < A.q) (hZ : aux.total (fun b => A.Z b b) = A.q)
    (hR : aux.total (fun a => A.p a * A.R a a) = A.q)
    (h : trace A = true) (k : stationary A = true) : A.Exact := by
  simp only [aux.spec] at ht hdr hdz hZ hR
  refine ⟨hm,hn,hp,ht,⟨hr,hdr⟩,⟨hz,hdz⟩,hq,hZ,hR,fun a c => ?_,fun b d => ?_⟩
  · by_cases he : a = c <;>
      simpa only [Fintype.sum_prod_type,← eq_sub_iff_add_eq,he,ite_true,ite_false] using sound _ _ _ _ _ _ h a c
  · by_cases he : b = d <;>
      simpa only [Fintype.sum_prod_type,← eq_sub_iff_add_eq,Finset.mul_sum,mul_assoc,he,
        ite_true,ite_false] using sound _ _ _ _ _ _ k b d

theorem zero_update (s : Column) (j : C) (x : Ind) :
    (s j=x.1 ∧ s=0 ∧ Function.update s j x.2=0) ↔ (s=0 ∧ x=(0,0)) := by
  constructor
  · rintro ⟨h,rfl,k⟩
    have hh := congrFun k j
    rw [Function.update_self] at hh
    exact ⟨rfl,Prod.ext h.symm hh⟩
  · rintro ⟨rfl,rfl⟩
    exact ⟨rfl,rfl,Function.update_eq_self _ _⟩

theorem fixOne (H : Column → Column → ℤ) (z : ℤ) (j : C) (x : Ind) :
    localOne (fun s t => H s t + if s=0 ∧ t=0 then z else 0) j x =
    localOne H j x + if x=(0,0) then z else 0 := by
  unfold localOne
  have ha (p : Prop) [Decidable p] (a b : ℤ) :
      (if p then a+b else 0) = (if p then a else 0) + if p then b else 0 := by split <;> simp
  simp only [ha,Finset.sum_add_distrib,← ite_and,zero_update]
  simp only [ite_and,Finset.sum_ite_eq',Finset.mem_univ,ite_true]

theorem tw (p : Prop) [Decidable p] (a : ℤ) :
    (if p then if p then a else 0 else 0) = if p then a else 0 := by split <;> simp_all

theorem L_spec (j : C) (x : Ind) (h : enter A P j x = true) (b d : Aux) :
    A.lOne j x b d = L A P j x b d := by
  unfold Input.lOne Input.incoming L
  rw [fixOne]
  congr 1
  have he := sound _ _ _ _ _ _ h b d
  simpa only [localOne,Fintype.sum_prod_type,ite_mul,mul_ite,zero_mul,mul_zero,
    tw,mul_assoc,← Finset.ite_sum_zero] using he

theorem R_spec (j : C) (x : Ind) (h : leave A P j x = true) (b d : Aux) :
    A.rOne j x b d = R A P j x b d := by
  unfold Input.rOne Input.outgoing R
  rw [fixOne]
  congr 1
  have he := sound _ _ _ _ _ _ h b d
  simpa only [localOne,Fintype.sum_prod_type,ite_mul,mul_ite,zero_mul,mul_zero,
    tw,← Finset.ite_sum_zero] using he

theorem vert_spec (hA : A.Exact) (h : middle A P = true) (s t : Column) :
    (∑ b, A.incoming s t b b) = corrected A P s t := by
  have he := sound _ _ _ _ _ _ h s t
  simp only [Fintype.sum_prod_type,mul_assoc] at he
  rw [Finset.sum_comm] at he
  simp only [Input.incoming,Finset.sum_add_distrib,he,← Finset.ite_sum_zero,hA.traceZ,
    corrected,Bool.and_eq_true,zero_iff]

theorem sheet_spec (hA : A.Exact) (h : middle A P = true)
    (hl : ∀ j x, enter A P j x = true) (hr : ∀ j x, leave A P j x = true)
    (hb : ∀ j, hor A P j = true) : A.sheet = sheet A P := by
  unfold Input.sheet sheet
  congr 1
  · simp only [aux.spec,L_spec A P _ _ (hl _ _)]
  · funext j x y
    simp only [col.spec,Input.vPair,localPair]
    rw [Finset.sum_comm]
    simp only [← Finset.ite_sum_zero,vert_spec A P hA h]
  · funext j x y
    simpa only [Fintype.sum_prod_type,L_spec A P _ _ (hl _ _),R_spec A P _ _ (hr _ _)] using
      sound _ _ _ _ _ _ (hb j) x y

end Strip.Check
end Nematic
