module

public import Nematic.TensorBound

/-!
# Oriented edges meeting the support of a finitely supported field
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace Nematic


namespace Patch

variable {F : Finset Cell}
abbrev Link := Cell × Bool
def tip (e : Link) := e.1 + step e.2
def out (F : Finset Cell) := F ×ˢ (Finset.univ : Finset Bool)
def back (e : Link) : Link := (e.1 - step e.2,e.2)
def links (F : Finset Cell) := out F ∪ (out F).image back
def region (F : Finset Cell) := F ∪ ((links F).image Prod.fst ∪ (links F).image tip)

theorem back_inj : Function.Injective back := by
  rintro ⟨x,a⟩ ⟨y,b⟩ he
  simp [back] at he
  obtain ⟨he,rfl⟩ := he
  simp_all

theorem start_mem {x : Cell} (hx : x ∈ F) (a : Bool) : (x,a) ∈ links F :=
  Finset.mem_union_left _ (by simp [out,hx])

theorem end_mem {x : Cell} (hx : x ∈ F) (a : Bool) : (x-step a,a) ∈ links F :=
  Finset.mem_union_right _ (Finset.mem_image.mpr ⟨(x,a),by simp [out,hx],rfl⟩)

theorem sub (F : Finset Cell) : F ⊆ region F := Finset.subset_union_left

def edge (e : links F) : region F × region F :=
  (⟨e.val.1,Finset.mem_union_right _ (Finset.mem_union_left _
    (Finset.mem_image_of_mem _ e.property))⟩,⟨tip e.val,Finset.mem_union_right _
    (Finset.mem_union_right _ (Finset.mem_image_of_mem _ e.property))⟩)

theorem step_inj : Function.Injective step := by
  intro a b
  cases a <;> cases b <;> simp [step]

theorem edge_inj : Function.Injective (edge (F := F)) := by
  intro e d h
  have ha : e.val.1 = d.val.1 := congrArg Subtype.val (congrArg Prod.fst h)
  have hb : tip e.val = tip d.val := congrArg Subtype.val (congrArg Prod.snd h)
  rw [tip,tip,ha] at hb
  exact Subtype.ext (Prod.ext ha (step_inj (add_left_cancel hb)))

def bonds (F : Finset Cell) : Bonds (region F) := (links F).attach.image edge

theorem neighborhood (F : Finset Cell) :
    Neighborhood (inPatch (region F)) (bonds F) (fun x => x.val ∈ F) := by
  constructor
  · intro e he
    obtain ⟨z,_,rfl⟩ := Finset.mem_image.mp he
    exact ⟨z.val.2,rfl⟩
  intro x hx a
  let i : links F := ⟨(x.val,a),start_mem hx a⟩
  let j : links F := ⟨(x.val-step a,a),end_mem hx a⟩
  have he : (edge j).2 = x := Subtype.ext (sub_add_cancel _ _)
  refine ⟨⟨(edge i).2,Finset.mem_image.mpr ⟨i,Finset.mem_attach _ _,rfl⟩,rfl⟩,?_⟩
  exact ⟨(edge j).1,Finset.mem_image.mpr ⟨j,Finset.mem_attach _ _,Prod.ext rfl he⟩,
    (sub_add_cancel _ _).symm⟩

theorem edge_sum (F : Finset Cell) (g : Cell → Cell → ℝ) :
    (∑ e ∈ bonds F, g e.1.val e.2.val) = ∑ e ∈ links F, g e.1 (tip e) := by
  rw [bonds,Finset.sum_image edge_inj.injOn]
  exact Finset.sum_attach _ (fun e => g e.1 (tip e))

theorem site_sum (F : Finset Cell) (g : Cell → ℝ) (hg : ∀ x, x ∉ F → g x = 0) :
    (∑ x : region F, g x.val) = ∑ x ∈ F, g x := by
  rw [Finset.sum_subset (sub F) (fun x _ => hg x)]
  exact Finset.sum_attach _ g

theorem start_sum (F : Finset Cell) (g : Link → ℝ) (hg : ∀ e, e.1 ∉ F → g e = 0) :
    (∑ e ∈ links F, g e) = ∑ x ∈ F, ∑ a, g (x,a) := by
  have he (e : Link) (_h : e ∈ links F) (he : e ∉ out F) : g e = 0 :=
    hg _ (by simpa [out] using he)
  rw [← Finset.sum_subset (show out F ⊆ links F from Finset.subset_union_left) he,
    out,Finset.sum_product]

theorem end_sum (F : Finset Cell) (g : Link → ℝ) (hg : ∀ e, tip e ∉ F → g e = 0) :
    (∑ e ∈ links F, g e) = ∑ x ∈ F, ∑ a, g (x-step a,a) := by
  have he (e : Link) (_h : e ∈ links F) (he : e ∉ (out F).image back) : g e = 0 :=
    hg _ (fun ht => he (Finset.mem_image.mpr ⟨(tip e,e.2),by simp [out,ht],by simp [back,tip]⟩))
  rw [← Finset.sum_subset (show (out F).image back ⊆ links F from Finset.subset_union_right) he,
    Finset.sum_image back_inj.injOn,out,Finset.sum_product]
  rfl

end Patch
end Nematic
