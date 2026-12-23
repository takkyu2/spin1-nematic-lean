module

public import Nematic.Tile
public import Nematic.Panel

/-!
# Lifting the checked four-site action to a larger configuration
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace Nematic


namespace Tile
open Matrix Ledger Digits

variable {n : ℕ} (p : Four ↪ Fin n)

def add4 (f : Four → ℕ) := f 0 + (f 1 + f 2 + f 3)

theorem four_sum (f : Four → ℕ) : add4 f = ∑ i, f i := by
  rw [Fin.sum_univ_succ,Fin.sum_univ_three]
  rfl

def take (s : ℕ) := add4 fun i => digit s (p i).val * 3^i.val
def spread (s : ℕ) := add4 fun i => digit s i.val * 3^(p i).val

theorem take_rank (σ : Config (Fin n)) : take p (rank σ) = rank (σ ∘ p) := by
  simp only [take,four_sum,digit_rank]
  rfl

theorem rank_patch (σ : Config (Fin n)) (i : ℕ) :
    rank (patch p σ (unrank 4 i)) = rank σ - spread p (rank (σ ∘ p)) + spread p i := by
  let F := Finset.univ.map p
  let away := fun s : Config (Fin n) => ∑ j ∈ Fᶜ, (s j).val * 3^j.val
  have hf (s : Config (Fin n)) :
      rank s = (∑ k, (s (p k)).val * 3^(p k).val) + away s := by
    rw [Digits.rank,← Finset.sum_add_sum_compl F]
    congr 1
  have ha : away (patch p σ (unrank 4 i)) = away σ := by
    refine Finset.sum_congr rfl fun j hj => ?_
    have he : j ∉ Set.range p := by
      rintro ⟨k,rfl⟩
      exact (Finset.mem_compl.mp hj) (Finset.mem_map.mpr ⟨k,Finset.mem_univ _,rfl⟩)
    rw [patch_out _ _ he]
  rw [hf,hf σ,ha]
  simp only [patch_in,spread,four_sum,digit_rank,Function.comp_apply,Nat.add_sub_cancel_left]
  exact Nat.add_comm _ _

theorem lifted (A : Op Four) (ψ : Wave (Fin n)) (σ : Config (Fin n)) :
    (extendOp p A *ᵥ ψ) σ = (A *ᵥ fun u => ψ (patch p σ u)) (σ ∘ p) := by
  have h := extend_mulVec p A ψ (fun j => σ j) (σ ∘ p)
  have he : glue p (fun j => σ j) (σ ∘ p) = σ := patch_id p σ
  rw [he] at h
  exact h

structure Piece (n : ℕ) where
  sites : Four ↪ Fin n
  block : Block

namespace Piece
variable (P : Piece n)

def op := extendOp P.sites (matrix P.block.ops)

def targets (s : ℕ) : Row :=
  let t := take P.sites s
  let outside := s - spread P.sites t
  (P.block.data t).map fun z => (outside + spread P.sites z.1,z.2)

theorem action (h : P.block.valid = true) (ψ : Wave (Fin n)) (σ : Config (Fin n)) :
    (P.op *ᵥ ψ) σ = linear (fun i => ψ (unrank n i)) (P.targets (rank σ)) := by
  rw [op,lifted,P.block.correct h]
  simp only [linear,targets,take_rank,List.map_map]
  refine congrArg List.sum (List.map_congr_left fun z _ => ?_)
  rw [Function.comp_apply]
  dsimp only
  rw [← rank_patch,unrank_rank]

end Piece
end Tile
end Nematic
