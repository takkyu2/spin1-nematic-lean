module

public import Nematic.SeamGate

/-!
# Installing the boundary gates on the finite strip array
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace Nematic


namespace Strip
variable {X D : Type} [Fintype D] [Fintype X] {n r i : ℕ}
  {S : Source D} {m : Table X} {p : ℕ → ℕ → C → X} {U : Op Bool} {V : Op X}

def boundary (p : ℕ → ℕ → C → X) (r i : ℕ) (a : Bool) :=
  if a then p r i 2 else p (r+1) i 0

namespace Stack
variable (h : Stack S n m p)
include h

theorem disjoint {r s i j : ℕ} (hr : r < n) (hs : s < n) (hi : i ≤ n)
    (hj : j ≤ n) {a b : Bool} (he : boundary p r i a = boundary p s j b) :
    r = s ∧ i = j ∧ a = b := by
  cases a <;> cases b
  · obtain ⟨hr',hi',_⟩ := h.legal _ hr _ hs _ hi _ hj 0 0 he
    exact ⟨Nat.succ.inj hr',hi',rfl⟩
  · exact (h.neq hr hs.le hi hj (a:=0) (b:=2) (.inr (.inr (by decide))) he).elim
  · exact (h.neq hr.le hs hi hj (a:=2) (b:=0) (.inr (.inr (by decide))) he).elim
  · obtain ⟨hr',hi',_⟩ := h.legal _ hr.le _ hs.le _ hi _ hj 2 2 he
    exact ⟨hr',hi',rfl⟩

def edge (h : Stack S n m p) (hr : r < n) (hi : i ≤ n) : Bool ↪ X :=
  ⟨boundary p r i,fun _ _ he => (h.disjoint hr hr hi hi he).2.2⟩

end Stack

structure Joined (h : Stack S n m p) (U : Op Bool) (V : Op X) : Prop where
  localGate : IsGate U
  gate : IsGate V
  center : ∀ r ≤ n, ∀ i ≤ n, ∀ s, act V (unitOp (p r i 1) s) = unitOp (p r i 1) s
  endpt : ∀ r, ∀ hr : r < n, ∀ i, ∀ hi : i ≤ n, ∀ b s,
    act V (unitOp (boundary p r i b) s) = extendOp (h.edge hr hi) (act U (unitOp b s))

theorem Stack.layer (h : Stack S n m p) (hn : 0 < n) (hu : IsGate U) :
    ∃ V, Joined h U V := by
  let I := Fin n × Fin (n+1)
  let f : I → Bool ↪ X := fun z => h.edge (r:=z.1) (i:=z.2) z.1.isLt (Nat.le_of_lt_succ z.2.isLt)
  have hd (z y : I) (hn : z ≠ y) (a b : Bool) : f z a ≠ f y b := by
    intro he
    obtain ⟨he',he'',_⟩ := h.disjoint z.1.isLt y.1.isLt
      (Nat.le_of_lt_succ z.2.isLt) (Nat.le_of_lt_succ y.2.isLt) (a:=a) (b:=b) he
    exact hn (Prod.ext (Fin.ext he') (Fin.ext he''))
  let _ : NeZero n := ⟨hn.ne'⟩
  obtain ⟨V,hv,hg,hc⟩ := gate_layer f hd hu
  refine ⟨V,hu,hv,fun r hr i hi s => hc _ (fun z b => ?_) s,
    fun r hr i hi b s => hg (⟨r,hr⟩,⟨i,by omega⟩) b s⟩
  cases b
  · exact h.neq z.1.isLt hr (Nat.le_of_lt_succ z.2.isLt) hi (a:=0) (b:=1) (.inr (.inr (by decide)))
  · exact h.neq z.1.isLt.le hr (Nat.le_of_lt_succ z.2.isLt) hi (a:=2) (b:=1) (.inr (.inr (by decide)))

namespace Joined
variable {h : Stack S n m p} (g : Joined h U V)
include g

theorem valid : post m V ∈ ensembles X := post_normal h.valid g.gate

theorem bond (x y : X) (s t : Ind) :
    post m V [(x,s),(y,t)] = moment m (act V (unitOp x s) * act V (unitOp y t)) := by
  simp only [post,wordOp_cons,wordOp_nil,mul_one,g.gate.act_mul]

theorem seam (hr : r < n) (hi : i ≤ n) (s t : Ind) :
    post m V [(p (r+1) i 0,s),(p r i 2,t)] =
      moment m (extendOp (h.edge hr hi) (act U (unitOp false s * unitOp true t))) := by
  change post m V [(boundary p r i false,s),(boundary p r i true,t)] = _
  rw [g.bond,g.endpt _ hr _ hi,g.endpt _ hr _ hi,← extend_mul]
  rw [g.localGate.act_mul]

end Joined
end Strip
end Nematic
