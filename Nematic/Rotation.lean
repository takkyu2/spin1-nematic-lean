module

public import Nematic.Signs

/-!
# Common real changes of Cartesian basis
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace Nematic


abbrev RMat := Matrix C C ℝ

def Frame (R : RMat) := Rᵀ * R = 1

def liftR (R : RMat) : Mat := R.map Complex.ofReal

def entry (R : RMat) (a i : Ind) : ℂ := ↑(R a.1 i.1 * R a.2 i.2)

def blade (R : RMat) (a : Ind) : Mat := Matrix.of fun i j => entry R a (i,j)

theorem Frame.contract {R : RMat} (h : Frame R) (i j : C) :
    ∑ a, R a i * R a j = if i = j then 1 else 0 := by
  simpa [Matrix.mul_apply,Matrix.one_apply] using congrArg (fun A : RMat => A i j) h

theorem Frame.gate {R : RMat} (h : Frame R) : (liftR R)ᴴ * liftR R = 1 := by
  ext i j
  simp [Matrix.mul_apply,liftR,← Complex.ofReal_mul,← Complex.ofReal_sum,h.contract,Matrix.one_apply]
  split <;> simp

theorem Frame.ortho {R : RMat} (h : Frame R) (i j : Ind) :
    ∑ a : Ind, entry R a i * entry R a j = if i=j then 1 else 0 := by
  have he (a b : C) : entry R (a,b) i * entry R (a,b) j =
      ↑((R a i.1 * R a j.1) * (R b i.2 * R b j.2)) := by simp [entry]; ring
  rw [Fintype.sum_prod_type]
  simp only [he,← Complex.ofReal_sum,← Finset.mul_sum,← Finset.sum_mul,h.contract]
  simp [Prod.ext_iff,ite_and,mul_ite]
  split_ifs <;> simp_all

theorem rotate_matrix (R : RMat) (a : Ind) :
    (liftR R)ᴴ * Matrix.single a.1 a.2 1 * liftR R = blade R a := by
  ext i j
  simp [Matrix.mul_apply,Matrix.single_apply,liftR,blade,entry,ite_and,mul_ite,ite_mul]

section Rotate
variable {X : Type} [Fintype X] {R : RMat} {m : Table X}

/-- The action on every single-site matrix is implemented by the same global unitary. -/
theorem Frame.pack (h : Frame R) (X : Type) [Fintype X] :
    ∃ V : Op X, IsGate V ∧ ∀ i a, act V (unitOp i a) = put i (blade R a) := by
  have hg (i : X) : IsGate (put i (liftR R)) := by
    rw [IsGate,put_adj,← put_mul,h.gate,put_one]
  obtain ⟨V,hv,he⟩ := pack_gates _ hg Finset.univ
  refine ⟨V,hv,?_⟩
  intro i a
  have hd : unitOp i a = put i (Matrix.single a.1 a.2 1) := by simp [put_single]
  have hf : act (put i (liftR R)) (unitOp i a) = put i (blade R a) := by
    rw [act,hd,put_adj,← put_mul,← put_mul,rotate_matrix]
  rw [he i _ (fun j hj => ⟨hd.symm ▸ put_comm (Ne.symm hj) _ _,by rw [hf]; exact put_comm hj.symm _ _⟩)]
  simp [hf]

omit [Fintype X] in
def turn (R : RMat) (m : Table X) : Table X
  | [] => m []
  | (x,a)::w => ∑ i, entry R a i * turn R (fun v => m ((x,i)::v)) w

omit [Fintype X] in
theorem continuous_turn (R : RMat) (w : Word X) :
    Continuous (fun m : Table X => turn R m w) := by
  induction w with
  | nil => exact continuous_apply _
  | cons p w ih =>
    simp only [turn]
    exact continuous_finsetSum _ fun i _ => continuous_const.mul
      (ih.comp <| continuous_pi fun _ => continuous_apply _)

omit [Fintype X] in
theorem turn_map {Y : Type} (R : RMat) (f : Y → X) (m : Table X) (w : Word Y) :
    turn R m (relabel f w) = turn R (fun u => m (relabel f u)) w := by
  induction w generalizing m with
  | nil => rfl
  | cons p w ih => rcases p with ⟨x,a⟩; simp only [relabel_cons,turn,ih]

theorem turn_act {V : Op X} (hV : IsGate V)
    (h : ∀ i a, act V (unitOp i a) = put i (blade R a)) (m : Table X) (w : Word X) :
    turn R (fun v => moment m (wordOp v)) w = moment m (act V (wordOp w)) := by
  suffices ∀ A, turn R (fun v => moment m (A * wordOp v)) w =
      moment m (A * act V (wordOp w)) by simpa using this 1
  induction w with
  | nil => simp [turn,hV.one]
  | cons p w ih =>
    rcases p with ⟨x,a⟩
    intro A
    simp only [turn,wordOp_cons,hV.act_mul,h,put,blade,Matrix.of_apply,
      Finset.sum_mul,Finset.mul_sum,smul_mul_assoc,mul_smul_comm,moment_sum,moment_smul,
      ← mul_assoc,ih]

theorem turn_normal (h : Frame R) (hm : m ∈ ensembles X) : turn R m ∈ ensembles X := by
  have hr : Rep m := ensemble_family hm
  obtain ⟨V,hv,h⟩ := h.pack X
  apply Rep.normal _ (by simpa [turn] using ensemble_empty hm)
  have he : turn R m = fun w => moment m (Vᴴ * wordOp w * V) := by
    funext w
    simpa only [funext hr.word,act] using turn_act hv h m w
  rw [he]
  exact hr.post _

end Rotate

section Invariance
variable {X : Type} {R : RMat}

theorem contract_two (h : Frame R) (f : Ind → Ind → ℂ)
    (g : Ind → Ind) (hg : ∀ a i, entry R (g a) i = entry R a (g i))
    (hi : Function.Involutive g) :
    (∑ a : Ind, ∑ i, entry R a i * ∑ j, entry R (g a) j * f i j) = ∑ a, f a (g a) := by
  simp only [Finset.mul_sum,← mul_assoc,hg]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  rw [Finset.sum_comm]
  have he (j) : i = g j ↔ j = g i := by
    constructor <;> rintro rfl <;> simp [hi _]
  simp only [← Finset.sum_mul,h.ortho,he,ite_mul,one_mul,zero_mul]
  simp

theorem turn_gain (h : Frame R) (J K : ℝ) (m : Table X) (x y : X) :
    gain J K (turn R m) x y = gain J K m x y := by
  let f : Ind → Ind → ℂ := fun i j => m [(x,i),(y,j)]
  have ht := contract_two h f Prod.swap
    (by intro a i; simp [entry,mul_comm]) (fun _ => rfl)
  have hp := contract_two h f id (fun _ _ => rfl) (fun _ => rfl)
  rw [Fintype.sum_prod_type,Fintype.sum_prod_type (f := fun a => f a a.swap)] at ht
  rw [Fintype.sum_prod_type,Fintype.sum_prod_type (f := fun a => f a (id a))] at hp
  simp only [Prod.swap_prod_mk,f,id_eq] at ht hp
  simp only [gain,turn,Finset.sum_add_distrib,← Finset.mul_sum,← Complex.re_sum,ht,hp]

theorem turn_score (h : Frame R) (J K : ℝ) (E : Bonds X) (m : Table X) :
    score J K E (turn R m) = score J K E m :=
  Finset.sum_congr rfl fun _ _ => turn_gain h _ _ _ _ _

theorem Near.turns {B : ℕ → Box X} {m : Samples B} {J K : ℝ}
    (hm : Near J K B m) (h : Frame R) : Near J K B (fun n => turn R (m n)) := by
  obtain ⟨hn,e,he,hg⟩ := hm
  exact ⟨fun n => turn_normal h (hn n), e,he, fun n p hp => by
    rw [turn_score h]; exact hg n p hp⟩

end Invariance
end Nematic
