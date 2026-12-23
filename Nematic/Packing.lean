module

public import Nematic.Bragg

/-!
# Separated translates of an arbitrary finite region on even tori
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace Nematic


def lattice : SimpleGraph Cell where
  Adj x y := ∃ a, x + step a = y ∨ y + step a = x
  symm := ⟨by rintro x y ⟨a,ha⟩; exact ⟨a,ha.symm⟩⟩
  loopless := ⟨by rintro x ⟨a,ha⟩; have he := or_self_iff.mp ha; cases a <;> simp [step] at he⟩

theorem lattice_connected : lattice.Connected := by
  refine ⟨?_⟩
  have hs (a x) : lattice.Reachable 0 (x+step a) = lattice.Reachable 0 x := by
    have he : lattice.Adj x (x+step a) := ⟨a,Or.inl rfl⟩
    exact propext ⟨fun h => h.trans he.symm.reachable,fun h => h.trans he.reachable⟩
  have h (x : Cell) : lattice.Reachable 0 x := by
    rw [constant_of_steps (fun y => lattice.Reachable 0 y) hs x]
  exact fun x y => (h x).symm.trans (h y)

theorem lattice_edge (L : ℕ) (z : Cell) {x y : Cell} (h : lattice.Adj x y) :
    (project L (z+x),project L (z+y)) ∈ (torus L).edges ∨
    (project L (z+y),project L (z+x)) ∈ (torus L).edges := by
  have he (v : Cell) (a : Bool) :
      (project L (z+v),project L (z+(v+step a))) ∈ (torus L).edges :=
    Finset.mem_image.mpr ⟨(project L (z+v),a),Finset.mem_univ _,by simp [← add_assoc]⟩
  obtain ⟨a,h|h⟩ := h
  · rw [← h]; exact Or.inl (he _ _)
  · rw [← h]; exact Or.inr (he _ _)

def stride (r : ℕ) := 2*r+2

def packedL (r n : ℕ) := stride r * (n+3)-3

theorem packedL_size (r n : ℕ) : packedL r n + 3 = stride r * (n+3) := by
  apply Nat.sub_add_cancel
  unfold stride
  nlinarith

theorem packedL_even (r n : ℕ) : Even (packedL r n + 3) := by
  rw [packedL_size]
  exact (show Even (stride r) from ⟨r+1,by unfold stride; omega⟩).mul_right _

theorem packedL_limit (r : ℕ) : Tendsto (packedL r) atTop atTop := by
  refine tendsto_atTop_mono (fun n => ?_) tendsto_id
  change n ≤ packedL r n
  rw [packedL,stride]
  have he : n+3 ≤ (2*r+2)*(n+3) := Nat.le_mul_of_pos_left _ (by omega)
  omega

theorem packed_volume (r n : ℕ) :
    volume (packedL r n) = (stride r : ℝ)^2 * volume n := by
  have he := congrArg (fun n : ℕ => (n : ℝ)) (packedL_size r n)
  simp only [Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat] at he
  rw [volume_eq,volume_eq,he,mul_pow]

def origin (r : ℕ) {n : ℕ} (i : Site n) : Cell :=
  (↑(stride r * i.1.val + r),↑(stride r * i.2.val + r))

def locate (r : ℕ) {n : ℕ} (i : Site n) (x : Cell) : Site (packedL r n) :=
  project (packedL r n) (origin r i + x)

def Inside (r : ℕ) (x : Cell) := x.1.natAbs ≤ r ∧ x.2.natAbs ≤ r

theorem inside_region (F : Finset Cell) : ∃ r, ∀ x ∈ F, Inside r x := by
  refine ⟨F.sup (fun x => max x.1.natAbs x.2.natAbs),fun x hx => ?_⟩
  exact ⟨(le_max_left _ _).trans (Finset.le_sup (f := fun y : Cell =>
    max y.1.natAbs y.2.natAbs) hx),(le_max_right _ _).trans (Finset.le_sup
      (f := fun y : Cell => max y.1.natAbs y.2.natAbs) hx)⟩

theorem strip_inside {r n : ℕ} (i : Coord n) {x : ℤ} (h : x.natAbs ≤ r) :
    (↑(stride r * i.val + r) + x : ℤ) ∈ Set.Ico 0 (↑(packedL r n + 3 : ℕ)) := by
  have hi := i.val_lt
  have he := Nat.mul_le_mul_left (stride r) (show i.val + 1 ≤ n+3 from hi)
  rw [Nat.mul_add,Nat.mul_one] at he
  rw [Set.mem_Ico,packedL_size]
  unfold stride at *
  omega

theorem lift_locate {r n : ℕ} (i : Site n) {x : Cell} (hx : Inside r x) :
    liftSite (packedL r n) (locate r i x) = origin r i + x := by
  have hf {a : ℤ} (ha : a ∈ Set.Ico 0 (↑(packedL r n + 3 : ℕ))) :
      ((a : Coord (packedL r n)).val : ℤ) = a := by
    rw [ZMod.val_intCast,Int.emod_eq_of_lt ha.1 ha.2]
  exact Prod.ext (hf (strip_inside i.1 hx.1)) (hf (strip_inside i.2 hx.2))

theorem strip_unique {r n : ℕ} {i j : Coord n} {x y : ℤ} (hx : x.natAbs ≤ r)
    (hy : y.natAbs ≤ r)
    (he : (↑(stride r * i.val + r) + x : ℤ) = ↑(stride r * j.val + r) + y) : i = j := by
  have hf (a b : ℕ) (h : a < b) : stride r * a + (2*r+2) ≤ stride r * b := by
    simpa [Nat.mul_add,stride] using Nat.mul_le_mul_left (stride r) (Nat.succ_le_of_lt h)
  apply ZMod.val_injective
  by_contra h
  rcases lt_or_gt_of_ne h with hl|hl
  · have := hf _ _ hl; omega
  · have := hf _ _ hl; omega

theorem locate_unique {r n : ℕ} {i j : Site n} {x y : Cell}
    (hx : Inside r x) (hy : Inside r y) (he : locate r i x = locate r j y) :
    i = j ∧ x = y := by
  have h := congrArg (liftSite _) he
  rw [lift_locate i hx,lift_locate j hy] at h
  have hi : i = j := Prod.ext (strip_unique hx.1 hy.1 (congrArg Prod.fst h))
    (strip_unique hx.2 hy.2 (congrArg Prod.snd h))
  subst j
  exact ⟨rfl,add_left_cancel h⟩

end Nematic
