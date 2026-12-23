module

public import Nematic.LocalProbe

/-!
# Inserting a local projection at a fresh site
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace Nematic


namespace Probe
variable {V X : Type} [Fintype X] {M N : Joint V} {P A : Mat}
  {ω : Table V} {U : Ultrafilter V}

/-- Remote indices may be cycled even in the presence of a local test. -/
theorem cycle (h : Uniaxial M) (w : Word V) (i : Ind) (l : List Ind) :
    M w (i::l) = M w (l ++ [i]) := by
  refine closedConvexHull_min (t := {N : Joint V | N w (i::l) = N w (l ++ [i])})
    ?_ ?_ (isClosed_eq (by fun_prop) (by fun_prop)) h
  · rintro N ⟨η,p,n,_,_,_,he⟩
    simp only [Set.mem_ofPred_eq,he,List.map_cons,List.map_append,List.map_nil,
      List.prod_append,List.prod_cons,List.prod_nil,one_mul,mul_comm (axis p n i)]
  intro Q hQ R hR a b _ _ _
  simp only [Set.mem_ofPred_eq,Pi.add_apply,Pi.smul_apply] at *
  rw [hQ,hR]

def read (M : Joint V) (f : X ↪ V) (l : List Ind) (w : Word X) := M (relabel f w) l

theorem read_word (h : Uniaxial M) (f : X ↪ V) (l : List Ind) (w : Word X) :
    moment (read M f l) (wordOp w) = read M f l w := by
  refine closedConvexHull_min (t := {N : Joint V |
    moment (read N f l) (wordOp w) = read N f l w}) ?_ ?_
    (isClosed_eq (by unfold moment read; fun_prop) (by unfold read; fun_prop)) h
  · rintro N ⟨η,p,n,hη,_,_,he⟩
    let ρ : Table X := fun w => η (relabel f w)
    have hr : Rep ρ := hη.valid X f
    have hh := congrArg (· * (l.map (axis p n)).prod) (hr.word w)
    simp only [Set.mem_ofPred_eq,moment,read,ρ,he,Finset.sum_mul,mul_assoc] at hh ⊢
    exact hh
  intro Q hQ R hR a b _ _ _
  simp only [Set.mem_ofPred_eq,moment,read,Pi.add_apply,Pi.smul_apply,mul_add,mul_smul_comm,
    Finset.sum_add_distrib,← Finset.smul_sum] at *
  rw [hQ,hR]

def extra (M : Joint V) (f : X ↪ V) (D : Op X) (P : Mat) (x : V) : Joint V :=
  fun _ l => ∑ σ, ∑ τ, (Dᴴ*D) σ τ * ∑ i : Ind, P i.1 i.2 *
    M (relabel f (matrixWord σ τ) ++ [(x,i)]) l

theorem extra_limit (h : Local ω) (ha : Uniaxial (remote U ω)) (f : X ↪ V) (D : Op X)
    (P : Mat) :
    Tendsto (extra (remote U ω) f D P) U (𝓝 (push P (view (remote U ω) f D))) := by
  refine tendsto_pi_nhds.mpr fun w => tendsto_pi_nhds.mpr fun l => ?_
  have ht := tendsto_finsetSum Finset.univ fun σ _ =>
    tendsto_finsetSum Finset.univ fun τ _ =>
      (tendsto_finsetSum Finset.univ fun i _ =>
        (h.remote_tendsto U (relabel f (matrixWord σ τ)) i l).const_mul
          (P i.1 i.2)).const_mul ((Dᴴ*D) σ τ)
  simp only [cycle ha _ _ l] at ht
  rw [push_apply]
  simp only [view,tested,Finset.mul_sum,mul_left_comm (P _ _)]
  rw [Finset.sum_comm]
  simp only [Finset.sum_comm (s := Finset.univ (α := Ind))]
  simpa only [extra,Finset.mul_sum,matrixWord,matrixList,letter] using ht

theorem add_projector (ha : Uniaxial M) (f : X ↪ V) (D : Op X) (x : V) (hx : x ∉ Set.range f)
    (hp : Pᴴ = P ∧ P * P = P) :
    ∃ (j : Option X ↪ V) (B : Op (Option X)), extra M f D P x = view M j B := by
  let g : X ↪ Option X := ⟨some,Option.some_injective _⟩
  let j : Option X ↪ V := ⟨(Option.elim · x f), by
    intro a b he
    cases a <;> cases b
    · rfl
    · exact (hx ⟨_,he.symm⟩).elim
    · exact (hx ⟨_,he⟩).elim
    · exact congrArg some (f.injective he)⟩
  let B := extendOp g D * put none P
  have hc : Commute (extendOp g (Dᴴ*D)) (put none P) := by
    apply Commute.sum_right
    intro i _
    apply Commute.smul_right
    simpa using extend_commutes g (Dᴴ*D) [(none,i)] (fun _ => by simp [sites,g])
  have he : Bᴴ * B = extendOp g (Dᴴ*D) * put none P := by
    unfold B
    rw [Matrix.conjTranspose_mul,put_adj,hp.1,← extend_adj,
      mul_assoc,← mul_assoc (extendOp g Dᴴ),← extend_mul,← mul_assoc,← hc.eq,
      mul_assoc,← put_mul,hp.2]
  refine ⟨j,B,?_⟩
  funext w l
  change _ = moment (read M j l) (Bᴴ*B)
  have hu (σ τ : Config X) (i : Ind) :
      moment (read M j l) (wordOp (relabel g (matrixWord σ τ)) * unitOp none i) =
        M (relabel f (matrixWord σ τ) ++ [(x,i)]) l := by
    have e := read_word ha j l (relabel g (matrixWord σ τ) ++ [(none,i)])
    rw [wordOp_append,wordOp_cons,wordOp_nil,mul_one] at e
    rw [e]
    simp only [read,relabel_append,relabel_cons,relabel_nil,relabel_comp]
    rfl
  rw [he]
  conv_rhs => rw [matrix_expansion (Dᴴ*D)]
  simp only [extra,extend_sum,extend_smul,extend_word,Finset.sum_mul,
    smul_mul_assoc,moment_sum,moment_smul]
  simp only [put,Finset.mul_sum,mul_smul_comm,moment_sum,moment_smul,hu]

end Probe
end Nematic
