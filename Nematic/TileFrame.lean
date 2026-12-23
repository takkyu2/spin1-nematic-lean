module

public import Nematic.Shuffle

/-!
# Spatial averaging without changing bulk moments
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace Nematic


namespace Tile
open Matrix Stencil Angular Ledger

variable {n : ℕ} {ω : State} {B : Bank} {q : Fin n ↪ Cell} {l : Deck n}

structure Axis (n : ℕ) where
  map : Fin n → Fin n
  inv : ∀ i, map (map i) = i

def Axis.perm (a : Axis n) : Equiv.Perm (Fin n) := ⟨a.map,a.map,a.inv,a.inv⟩

def Axis.Fits (a : Axis n) (q : Fin n ↪ Cell) :=
  ∃ t x y z, ∀ i, q (a.map i) = rigid t x y z (q i)

structure Frame (n : ℕ) where
  useX : Bool
  useZ : Bool
  x : Axis n
  y : Axis n
  z : Axis n
  neutral : useX = false → ∀ i, x.map i = i
  comm : ∀ i, y.map (x.map i) = x.map (y.map i)

namespace Frame

def Fits (F : Frame n) (q : Fin n ↪ Cell) := F.x.Fits q ∧ F.y.Fits q ∧ F.z.Fits q

def double (a : Axis n) (l : Deck n) := l ++ transport a.perm l

def choose (b : Bool) (a : Axis n) (l : Deck n) : Deck n := if b then double a l else l

def build (F : Frame n) (l : Deck n) :=
  double F.y (choose F.useX F.x (choose F.useZ F.z l))

def factor (F : Frame n) : ℕ := 4 * (if F.useX then 2 else 1) * (if F.useZ then 2 else 1)

theorem valid_double (h : valid l) (a : Axis n) : valid (double a l) := by
  intro P hp
  rcases List.mem_append.mp hp with hP | hP
  · exact h _ hP
  · obtain ⟨Q,hQ,rfl⟩ := List.mem_map.mp hP
    exact h Q hQ

theorem valid_choose (h : valid l) (b : Bool) (a : Axis n) : valid (choose b a l) := by
  cases b
  · exact h
  · exact valid_double h a

theorem valid_build (F : Frame n) (h : valid l) : valid (F.build l) :=
  valid_double (valid_choose (valid_choose h _ _) _ _) _

theorem matched (ht : TI ω) (hs : PointGroup.Symmetric ω) (h : Matches q B ω l)
    {a : Axis n} (ha : a.Fits q) : Matches q B ω (double a l) := by
  intro P hp
  rcases List.mem_append.mp hp with h' | h'
  · exact h _ h'
  obtain ⟨P,hP,rfl⟩ := List.mem_map.mp h'
  obtain ⟨s,x,y,z,hz⟩ := ha
  intro t hT
  refine Eq.trans ?_ (h P hP t hT)
  change (read ω (rename q (rename (P.sites.trans a.perm.toEmbedding) t.w))).re = _
  have he : (q ∘ (P.sites.trans a.perm.toEmbedding)) =
      rigid s x y z ∘ (q ∘ P.sites) := funext fun i => hz (P.sites i)
  rw [rename_comp,he,← rename_comp,rigid_read ht hs,← rename_comp]
  rfl

theorem match_choose (ht : TI ω) (hs : PointGroup.Symmetric ω) (h : Matches q B ω l)
    {a : Axis n} (ha : a.Fits q) (b : Bool) : Matches q B ω (choose b a l) := by
  cases b
  · exact h
  · exact matched ht hs h ha

theorem codes_transport (l : Deck n) (f : Equiv.Perm (Fin n)) : codes (transport f l) = codes l := by
  simp [codes,transport,List.flatMap_map]

theorem twice (l : Deck n) (f : ℕ → ℝ) (a : Axis n) :
    value f (codes (double a l)) = 2 * value f (codes l) := by
  rw [double,show codes (l ++ transport a.perm l) = codes l ++ codes (transport a.perm l)
    by simp [codes],codes_transport,value_append,two_mul]

theorem optional (l : Deck n) (f : ℕ → ℝ) (a : Axis n) (b : Bool) :
    value f (codes (choose b a l)) = (if b then 2 else 1) * value f (codes l) := by
  cases b <;> simp [choose,twice]

open scoped ComplexOrder in
theorem bound {F : Frame n} (ht : TI ω) (hs : PointGroup.Symmetric ω) (hf : Fits F q)
    (h : aligned q B l = true) (s : ℤ)
    (hp : (operator (F.build l) + (s:ℂ) • (1 : Op (Fin n))).PosSemidef) :
    0 ≤ (F.factor:ℝ) * value (observe ω B) (codes l) + s := by
  have h₀ := matches_of_alignment ht hs h
  have h₁ := match_choose ht hs h₀ hf.2.2 F.useZ
  have h₂ := match_choose ht hs h₁ hf.1 F.useX
  have h₃ := Tile.bound ht (matched ht hs h₂ hf.2.1) s hp
  rw [twice,optional,optional] at h₃
  unfold factor
  push_cast
  convert h₃ using 1
  ring

end Frame
end Tile
end Nematic
