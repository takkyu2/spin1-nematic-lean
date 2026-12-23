module

public import Nematic.Remote

/-!
# Linear tests of joint moments
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace Nematic


variable {V : Type}

def size (A : Mat) : ℝ := ∑ i : Ind, ‖A i.1 i.2‖

theorem size_nn (A : Mat) : 0 ≤ size A := Finset.sum_nonneg fun _ _ => norm_nonneg _

def push (A : Mat) : Joint V →L[ℝ] Joint V where
  toFun M w l := ∑ i : Ind, A i.1 i.2 * M w (l ++ [i])
  map_add' M N := by
    ext w l : 2
    simp [mul_add,Finset.sum_add_distrib]
  map_smul' r M := by
    ext w l : 2
    simp [Finset.smul_sum,mul_left_comm]
  cont := by fun_prop

theorem push_apply (A : Mat) (M : Joint V) (w : Word V) (l : List Ind) :
    push A M w l = ∑ i : Ind, A i.1 i.2 * M w (l ++ [i]) := rfl

theorem push_bound (A : Mat) {M : Joint V} {t : ℝ}
    (h : ∀ w l, ‖M w l‖ ≤ t) (w : Word V) (l : List Ind) :
    ‖push A M w l‖ ≤ size A * t := by
  rw [push_apply,size,Finset.sum_mul]
  exact (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => by
    rw [norm_mul]; exact mul_le_mul_of_nonneg_left (h _ _) (norm_nonneg _))

theorem push_add (A B : Mat) (M : Joint V) : push (A+B) M = push A M + push B M := by
  ext w l : 2
  simp [push_apply,add_mul,Finset.sum_add_distrib]

theorem push_sub (A B : Mat) (M : Joint V) : push (A-B) M = push A M - push B M := by
  ext w l : 2
  simp [push_apply,sub_mul,Finset.sum_sub_distrib]

theorem push_smul (c : ℝ) (A : Mat) (M : Joint V) : push (c • A) M = c • push A M := by
  ext w l : 2
  simp [push_apply,mul_assoc,Finset.smul_sum]

theorem push_one (A : Joint V) (w : Word V) (l : List Ind) :
    push 1 A w l = ∑ a : C, A w (l ++ [(a,a)]) := by
  simp [push_apply,Matrix.one_apply,Fintype.sum_prod_type,ite_mul]

theorem push_unit {ω : Table V} (h : Local ω) (U : Ultrafilter V) :
    push 1 (remote U ω) = remote U ω := by
  ext w l : 2
  rw [push_one,h.remote_trace]

def tailAt (ω : Table V) (x : V) (A : Mat) : Table V :=
  fun w => ∑ i : Ind, A i.1 i.2 * ω (w ++ [(x,i)])

theorem tailAt_bound {ω : Table V} {t : ℝ} (h : ∀ w, ‖ω w‖ ≤ t)
    (x : V) (A : Mat) (w : Word V) : ‖tailAt ω x A w‖ ≤ size A * t := by
  rw [tailAt,size,Finset.sum_mul]
  exact (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => by
    rw [norm_mul]; exact mul_le_mul_of_nonneg_left (h _) (norm_nonneg _))

theorem tailAt_swap {ω : Table V} (h : Local ω) {x y : V} (hxy : x ≠ y)
    (A : Mat) (w : Word V) : tailAt (tailAt ω y A) x A w = tailAt (tailAt ω x A) y A w := by
  simp only [tailAt,Finset.mul_sum,← mul_assoc]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [mul_comm (A j.1 j.2),h.central (show x ∉ sites [(y,i)] by simp [sites,hxy])]

variable {ω : Table V}

theorem Local.push_limit (h : Local ω) (U : Ultrafilter V) (w : Word V) (A : Mat) :
    Tendsto (fun x => tailAt ω x A w) U (𝓝 (push A (remote U ω) w [])) :=
  tendsto_finsetSum _ fun i _ => (h.remote_tendsto U w i []).const_mul _

theorem Local.pair_limit (h : Local ω) (U : Ultrafilter V) (w : Word V) (A B : Mat) :
    Tendsto (fun x => ∑ i : Ind, A i.1 i.2 * push B (remote U ω) (w ++ [(x,i)]) [])
      U (𝓝 (push A (push B (remote U ω)) w [])) :=
  by
    simp only [push_apply,List.nil_append,List.cons_append]
    exact tendsto_finsetSum Finset.univ fun i _ =>
      (tendsto_finsetSum Finset.univ fun j _ =>
        (h.remote_tendsto U w i [j]).const_mul (B j.1 j.2)).const_mul (A i.1 i.2)

theorem Local.triple_limit (h : Local ω) (U : Ultrafilter V) (w : Word V) (A B D : Mat) :
    Tendsto (fun x => ∑ i : Ind, A i.1 i.2 * push B (push D (remote U ω)) (w ++ [(x,i)]) [])
      U (𝓝 (push A (push B (push D (remote U ω))) w [])) :=
  by
    simp only [push_apply,List.nil_append,List.cons_append]
    exact tendsto_finsetSum Finset.univ fun i _ =>
      (tendsto_finsetSum Finset.univ fun j _ =>
        (tendsto_finsetSum Finset.univ fun k _ =>
          (h.remote_tendsto U w i [j,k]).const_mul (D k.1 k.2)).const_mul
            (B j.1 j.2)).const_mul (A i.1 i.2)

theorem Local.tail_limit (h : Local ω) (U : Ultrafilter V) (w : Word V) (A B : Mat) (x : V) :
    Tendsto (fun y => tailAt (tailAt ω y B) x A w) U
      (𝓝 (∑ i : Ind, A i.1 i.2 * push B (remote U ω) (w ++ [(x,i)]) [])) :=
  tendsto_finsetSum _ fun i _ => (h.push_limit U (w ++ [(x,i)]) B).const_mul (A i.1 i.2)

theorem Local.push_pair (h : Local ω) {U : Ultrafilter V} (hu : Escapes U)
    (A B : Mat) (hp : ∀ x y, x ≠ y → 0 ≤ (tailAt (tailAt ω y B) x A []).re) :
    0 ≤ (push A (push B (remote U ω)) [] []).re := by
  refine ge_of_tendsto (Complex.continuous_re.continuousAt.tendsto.comp (h.pair_limit U [] A B)) ?_
  refine Eventually.of_forall fun x => ?_
  exact ge_of_tendsto (Complex.continuous_re.continuousAt.tendsto.comp (h.tail_limit U [] A B x))
    ((hu.ne x).mono fun y hxy => hp x y hxy)

theorem Local.push_triple (h : Local ω) {U : Ultrafilter V} (hu : Escapes U)
    (A B D : Mat) (hp : ∀ x y z, x ≠ y → y ≠ z → x ≠ z →
      0 ≤ (tailAt (tailAt (tailAt ω z D) y B) x A []).re) :
    0 ≤ (push A (push B (push D (remote U ω))) [] []).re := by
  have hf (x : V) := tendsto_finsetSum (Finset.univ : Finset Ind) fun i _ =>
    (h.pair_limit U [(x,i)] B D).const_mul (A i.1 i.2)
  have hg (x y : V) := tendsto_finsetSum (Finset.univ : Finset Ind) fun i _ =>
    (h.tail_limit U [(x,i)] B D y).const_mul (A i.1 i.2)
  refine ge_of_tendsto
    (Complex.continuous_re.continuousAt.tendsto.comp (h.triple_limit U [] A B D)) ?_
  refine Eventually.of_forall fun x => ?_
  refine ge_of_tendsto (Complex.continuous_re.continuousAt.tendsto.comp (hf x)) ?_
  filter_upwards [hu.ne x] with y hxy
  refine ge_of_tendsto (Complex.continuous_re.continuousAt.tendsto.comp (hg x y)) ?_
  filter_upwards [hu.ne y,hu.ne x] with z hyz hxz
  exact hp x y z hxy hyz hxz

end Nematic
