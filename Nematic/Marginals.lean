module

public import Nematic.Seams

/-!
# Six two-site reductions after coupling the strips
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace Nematic


namespace Strip

abbrev Pair := Ind → Ind → ℂ

structure Marginals where
  site : C → Ind → ℂ
  vert : C → Pair
  hor : C → Pair

variable {D X : Type} [Fintype D] [Fintype X]
  {S : Source D} {m : Table X} {p : ℕ → ℕ → C → X} {U : Op Bool} {V : Op X}
  {n r i : ℕ}

def Source.data (S : Source D) : Marginals where
  site j x := S.single [(j,x)]
  vert j x y := S.single [(j,x),(1,y)]
  hor j x y := S.double [(j,x)] [(j,y)]

def endpoint (U : Op Bool) (b : Bool) (i : Ind) : Pair :=
  entry (act U (unitOp b i))

def both (U : Op Bool) (i j : Ind) : Pair :=
  entry (act U (unitOp false i * unitOp true j))

namespace Marginals
variable (P : Marginals) (U : Op Bool)

def across : Pair := fun s t =>
  ∑ a, ∑ b, both U s t a b * (P.site 0 a * P.site 2 b)
def first : Pair := fun s t =>
  ∑ a, ∑ b, endpoint U false s a b * (P.vert 0 a t * P.site 2 b)
def last : Pair := fun s t =>
  ∑ a, ∑ b, endpoint U true s a b * (P.site 0 a * P.vert 2 b t)
def along (j : Bool) : Pair := fun s t =>
  ∑ a, ∑ b, ∑ c, ∑ d, endpoint U j s a b * endpoint U j t c d * (P.hor 0 a c * P.hor 2 b d)

end Marginals

namespace Joined
variable {h : Stack S n m p} (g : Joined h U V)
include g

theorem middle (hr : r ≤ n) (hi : i < n) (s t : Ind) :
    post m V [(p r i 1,s),(p r (i+1) 1,t)] = S.data.hor 1 s t := by
  rw [g.bond,g.center _ hr _ hi.le,g.center _ hr _ hi,moment_units h.rep]
  exact h.double _ hr _ hi [(1,s)] [(1,t)]

theorem across (hr : r < n) (hi : i ≤ n) (s t : Ind) :
    post m V [(p (r+1) i 0,s),(p r i 2,t)] = S.data.across U s t := by
  rw [g.seam hr hi,expand_gate]
  simp only [moment_sum,moment_smul,moment_units h.rep,Marginals.across]
  exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ =>
    congrArg (_ * ·) (h.single2 _ hr _ hr.le (by omega) _ hi [(0,a)] [(2,b)])

theorem first (hr : r < n) (hi : i ≤ n) (s t : Ind) :
    post m V [(p (r+1) i 0,s),(p (r+1) i 1,t)] = S.data.first U s t := by
  change post m V [(boundary p r i false,s),(p (r+1) i 1,t)] = _
  rw [g.bond,g.endpt _ hr _ hi,g.center _ hr _ hi,expand_gate]
  simp only [Finset.sum_mul,smul_mul_assoc,moment_sum,moment_smul,Marginals.first]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
  have hc := h.neq hr.le hr hi hi (a:=2) (b:=1) (.inr (.inr (by decide)))
  change entry _ a b * moment m (unitOp (p (r+1) i 0) a *
    unitOp (p r i 2) b * unitOp (p (r+1) i 1) t) = _
  rw [Matrix.mul_assoc,unitOp_commute hc]
  have he := (h.rep.word [(p (r+1) i 0,a),(p (r+1) i 1,t),(p r i 2,b)]).trans
    (h.single2 _ hr _ hr.le (by omega) _ hi [(0,a),(1,t)] [(2,b)])
  simp only [wordOp_cons,wordOp_nil,mul_one] at he
  rw [he]; rfl

theorem last (hr : r < n) (hi : i ≤ n) (s t : Ind) :
    post m V [(p r i 2,s),(p r i 1,t)] = S.data.last U s t := by
  change post m V [(boundary p r i true,s),(p r i 1,t)] = _
  rw [g.bond,g.endpt _ hr _ hi,g.center _ hr.le _ hi,expand_gate]
  simp only [Finset.sum_mul,smul_mul_assoc,moment_sum,moment_smul,Marginals.last]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
  change entry _ a b * moment m (unitOp (p (r+1) i 0) a *
    unitOp (p r i 2) b * unitOp (p r i 1) t) = _
  rw [Matrix.mul_assoc]
  have he := (h.rep.word [(p (r+1) i 0,a),(p r i 2,b),(p r i 1,t)]).trans
    (h.single2 _ hr _ hr.le (by omega) _ hi [(0,a)] [(2,b),(1,t)])
  simp only [wordOp_cons,wordOp_nil,mul_one] at he
  rw [he]; rfl

theorem along (hr : r < n) (hi : i < n) (j : Bool) (s t : Ind) :
    post m V [(boundary p r i j,s),(boundary p r (i+1) j,t)] = S.data.along U j s t := by
  rw [g.bond,g.endpt _ hr _ hi.le,g.endpt _ hr _ hi,expand_gate,expand_gate]
  simp only [Finset.sum_mul,smul_mul_assoc,moment_sum,moment_smul,Marginals.along]
  simp only [Finset.mul_sum,mul_smul_comm,moment_sum,moment_smul]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ =>
    Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun d _ => ?_
  have he := (h.rep.word [(p (r+1) i 0,a),(p r i 2,b),(p (r+1) (i+1) 0,c),
      (p r (i+1) 2,d)]).trans (h.cross hr hr.le (by omega) hi 0 2 a b c d)
  simp only [wordOp_cons,wordOp_nil,mul_one] at he
  rw [Matrix.mul_assoc,← mul_assoc]
  exact congrArg (endpoint U j s a b * endpoint U j t c d * ·) he

end Joined
end Strip
end Nematic
