module

public import Nematic.TestCost
public import Nematic.Sampling

/-!
# Evaluation of filtered states on disjoint words
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace Nematic


variable {X V : Type} [Fintype X] {m : Table X} {f : V → X} {F : Finset V}
  {A : Mat} {w : Word V}

def readTest (F : Finset V) (A : Mat) (c d : ℝ) (ω : Table V) (w : Word V) : ℂ :=
  ↑(c*c) * ω w + ↑(2*c*d) * cmean F (fun x => tailAt ω x A w) +
    ↑(d*d) * cmean F (fun x => cmean F fun y => tailAt (tailAt ω y A) x A w)

theorem continuous_readTest (F : Finset V) (A : Mat) (c d : ℝ) (w : Word V) :
    Continuous (fun ω : Table V => readTest F A c d ω w) := by
  unfold readTest cmean tailAt
  fun_prop

theorem testOp_adj (ha : Mirror A) (f : V → X) (F : Finset V) (c d : ℝ) :
    (testOp f F A c d)ᴴ = testOp f F A c d := by
  simp [testOp,totalOp,Matrix.conjTranspose_smul,Matrix.conjTranspose_sum,put_adj,ha.1]

theorem testOp_commutes (hd : ∀ x ∈ F, f x ∉ sites (relabel f w)) (A : Mat) (c d : ℝ) :
    Commute (testOp f F A c d) (wordOp (relabel f w)) := by
  refine ((Commute.one_left _).smul_left _).add_left (Commute.smul_left ?_ _)
  apply Commute.sum_left
  intro x hx
  apply Commute.sum_left
  intro i _
  exact (unitOp_word i (hd x hx)).smul_left _

theorem read_one (hm : Rep m) (f : V → X) (F : Finset V) (A : Mat) (w : Word V) :
    moment m (wordOp (relabel f w) * totalOp f F A) =
      ∑ x ∈ F, tailAt (fun v => m (relabel f v)) x A w := by
  simp only [totalOp,put,Finset.mul_sum,mul_smul_comm,moment_sum,moment_smul,tailAt,
    relabel_append,relabel_cons,relabel_nil]
  refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun i _ => congrArg _ ?_
  simpa only [wordOp_append,wordOp_cons,wordOp_nil,mul_one] using
    hm.word (relabel f w ++ [(f x,i)])

theorem read_two (hm : Rep m) (f : V → X) (F : Finset V) (A : Mat) (w : Word V) :
    moment m (wordOp (relabel f w) * totalOp f F A * totalOp f F A) =
      ∑ x ∈ F, ∑ y ∈ F, tailAt (tailAt (fun v => m (relabel f v)) y A) x A w := by
  have he (x y : V) : moment m (wordOp (relabel f w) * put (f x) A * put (f y) A) =
      tailAt (tailAt (fun v => m (relabel f v)) y A) x A w := by
    have hf (i j : Ind) :
        moment m (wordOp (relabel f w) * unitOp (f x) i * unitOp (f y) j) =
        m (relabel f (w ++ [(x,i)] ++ [(y,j)])) := by
      rw [← hm.word (relabel f _)]
      simp only [relabel_append,relabel_cons,relabel_nil,wordOp_append,wordOp_cons,wordOp_nil,mul_one]
    simp only [put,Finset.mul_sum,Finset.sum_mul,mul_smul_comm,smul_mul_assoc,
      moment_sum,moment_smul,hf,tailAt]
    rw [Finset.sum_comm]
    simp only [mul_left_comm]
  simp only [totalOp,Finset.sum_mul,Finset.mul_sum,moment_sum,he]
  rw [Finset.sum_comm]

theorem post_test (hm : Rep m) (ha : Mirror A)
    (hd : ∀ x ∈ F, f x ∉ sites (relabel f w)) (c d : ℝ) :
    post m (testOp f F A c d) (relabel f w) =
      readTest F A c d (fun v => m (relabel f v)) w := by
  rw [post,act,testOp_adj ha,(testOp_commutes hd _ _ _).eq]
  simp only [testOp,mul_add,add_mul,mul_smul_comm,smul_mul_assoc,mul_one,
    moment_add,moment_smul,hm.word,read_one hm,read_two hm,readTest,cmean,
    ← Finset.mul_sum,Complex.ofReal_mul,Complex.ofReal_inv,Complex.ofReal_natCast,
    Complex.ofReal_ofNat,div_eq_mul_inv]
  ring

variable {U : Ultrafilter V} {ω : Table V}

theorem readTest_limit (h : Local ω) (A : Mat) (c d : ℝ) {F : ℕ → Finset V}
    (hne : ∀ n, (F n).Nonempty) (hf : Tendsto (fun n => ((F n).card : ℝ)⁻¹) atTop (𝓝 0))
    {ε : ℕ → ℝ} (hε : Tendsto ε atTop (𝓝 0)) (he : ∀ n, 0 ≤ ε n)
    (w : Word V) (hc : ∀ᶠ n in atTop, captures U ω A (F n) (ε n) w) :
    Tendsto (fun n => readTest (F n) A c d ω w) atTop
      (𝓝 (testSquare (push A) c d (remote U ω) w [])) := by
  have h1 : Tendsto (fun n => cmean (F n) (fun x => tailAt ω x A w)) atTop
      (𝓝 (push A (remote U ω) w [])) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ hε
    filter_upwards [hc] with n hn
    exact cmean_bound (hne n) fun x hx => (hn.1 x hx).2.le
  have h2 : Tendsto (fun n => cmean (F n)
      (fun x => cmean (F n) fun y => tailAt (tailAt ω y A) x A w)) atTop
      (𝓝 (push A (push A (remote U ω)) w [])) := by
    let B := size A * (size A * 1) + size A * (size A * 1)
    have hb : Tendsto (fun n => ε n + ((F n).card : ℝ)⁻¹ * B) atTop (𝓝 0) := by
      simpa using hε.add (hf.mul_const B)
    rw [tendsto_iff_norm_sub_tendsto_zero]
    refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ hb
    filter_upwards [hc] with n hn
    refine cmean_pair_bound (hne n) (fun x hx y hy e => (hn.2 x hx y hy e).le) ?_ (he n)
    intro x _
    exact (norm_sub_le _ _).trans (add_le_add
      (tailAt_bound (tailAt_bound h.bound x A) x A w)
      (push_bound A (push_bound A (h.remote_bound U)) w []))
  simp only [testSquare_apply,Pi.add_apply,Pi.smul_apply,Complex.real_smul]
  exact ((tendsto_const_nhds (x := (↑(c*c) : ℂ) * ω w)).add
    (h1.const_mul (↑(2*c*d) : ℂ))).add (h2.const_mul (↑(d*d) : ℂ))

end Nematic
