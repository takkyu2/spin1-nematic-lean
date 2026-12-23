module

public import Nematic.Digits

/-!
# A row of a word, evaluated with swaps and opposite-color updates
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace Nematic


namespace Digits
open Matrix Stencil Angular

variable {n : ℕ}

def react (i j a b s : ℕ) :=
  s + a*3^i + b*3^j - digit s i * 3^i - digit s j * 3^j

def paths : Chain (Fin n) → ℕ → List ℕ
  | [], s => [s]
  | (g,i,j)::w, s =>
    if g then
      if digit s i.val + digit s j.val = 2 then
        paths w (react i.val j.val 0 2 s) ++
        paths w (react i.val j.val 1 1 s) ++
        paths w (react i.val j.val 2 0 s)
      else []
    else paths w (react i.val j.val (digit s j.val) (digit s i.val) s)

theorem react_rank (s : Config (Fin n)) {i j : Fin n} (h : i ≠ j) (a b : C) :
    react i.val j.val a.val b.val (rank s) =
    rank (Function.update (Function.update s i a) j b) := by
  rw [react,digit_rank,digit_rank,formula s i j h]

theorem onsite (x : Fin n) (a b : C) (ψ : Wave (Fin n)) (s : Config (Fin n)) :
    (unitOp x (a,b) *ᵥ ψ) s = if s x=a then ψ (Function.update s x b) else 0 := by
  rw [unitOp_apply]
  congr!

theorem T_action (ψ : Wave (Fin n)) (s : Config (Fin n)) {i j : Fin n} (h : i ≠ j) :
    (swapOp i j *ᵥ ψ) s = ψ (Function.update (Function.update s i (s j)) j (s i)) := by
  simp [swapOp,Matrix.sum_mulVec,← Matrix.mulVec_mulVec,onsite,Function.update_of_ne h.symm]

theorem P_action (ψ : Wave (Fin n)) (s : Config (Fin n)) {i j : Fin n} (h : i ≠ j) :
    (anti i j *ᵥ ψ) s = if (s i).val + (s j).val = 2 then
      ∑ a, ψ (Function.update (Function.update s i a) j (bar a)) else 0 := by
  have he : s j = bar (s i) ↔ (s i).val + (s j).val = 2 := by
    simp only [bar,Fin.ext_iff]
    omega
  simp [anti,Matrix.sum_mulVec,← Matrix.mulVec_mulVec,onsite,Function.update_of_ne h.symm,
    he]

def applyList (f : ℕ → ℂ) (s : List ℕ) := (s.map f).sum

theorem action (w : Chain (Fin n)) (hw : Valid w) (ψ : Wave (Fin n)) (s : Config (Fin n)) :
    (word w *ᵥ ψ) s = applyList (fun i => ψ (unrank n i)) (paths w (rank s)) := by
  induction w generalizing s with
  | nil => simp [word,paths,applyList]
  | cons z w ih =>
    rcases z with ⟨g,i,j⟩
    have hn : i ≠ j := hw _ List.mem_cons_self
    have hv : Valid w := fun e h => hw e (List.mem_cons_of_mem _ h)
    rw [show word ((g,i,j)::w) = atom (g,i,j) * word w by simp [word],← mulVec_mulVec]
    cases g
    · rw [show atom (false,i,j) = swapOp i j from rfl,T_action _ _ hn,paths]
      simp only [Bool.false_eq_true,ite_false,digit_rank,react_rank s hn]
      exact ih hv _
    · rw [show atom (true,i,j) = anti i j from rfl,P_action _ _ hn,paths]
      simp only [ite_true,digit_rank]
      split
      · rw [Fin.sum_univ_three,ih hv,ih hv,ih hv,← react_rank s hn,← react_rank s hn,
          ← react_rank s hn]
        simp [applyList,bar,add_assoc]
      · simp [applyList]

theorem count (w : Chain (Fin n)) (s : ℕ) : (paths w s).length ≤ 3^w.length := by
  induction w generalizing s with
  | nil => simp [paths]
  | cons z w ih =>
    rcases z with ⟨b,i,j⟩
    rw [paths,List.length_cons,pow_succ]
    split
    · split
      · rw [List.length_append,List.length_append]
        exact (add_le_add (add_le_add (ih _) (ih _)) (ih _)).trans_eq (by ring)
      · simp
    · exact (ih _).trans (by omega)

end Digits
end Nematic
