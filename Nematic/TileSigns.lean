module

public import Nematic.Motion
public import Nematic.ZeroLevel

/-!
# Simultaneous parity reduction for a zero-magnetization eigenvector
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace Nematic


namespace Tile
open Matrix Angular

variable {n : ℕ} {A : Op (Fin n)} {e f : Motion n} {v : Wave (Fin n)} {t : ℂ}

def polarity (a : Bool) : ℂ := if a then -1 else 1
def Signed (e : Motion n) (a : Bool) (v : Wave (Fin n)) :=
  ∀ σ, v (e σ) = polarity a * v σ

def combine (e : Motion n) (v : Wave (Fin n)) (a : Bool) : Wave (Fin n) :=
  v + polarity a • (v ∘ e)

theorem exists_sign (he : Function.Involutive e) (hv : v ≠ 0) :
    ∃ a : Bool, combine e v a ≠ 0 ∧ Signed e a (combine e v a) ∧
      (e = Equiv.refl _ → a = false) := by
  have hs (a) : Signed e a (combine e v a) := by
    intro σ
    cases a <;> simp [combine,he σ,polarity,add_comm]
  by_cases h : combine e v false = 0
  · have hp (σ) : v σ + v (e σ) = 0 := by
      simpa [combine,polarity] using congrFun h σ
    refine ⟨true,?_,hs _,?_⟩
    · intro hn
      apply hv
      funext σ
      have ht : v σ - v (e σ) = 0 := by
        simpa [combine,polarity,sub_eq_add_neg] using congrFun hn σ
      have hz := hp σ
      rw [sub_eq_zero.mp ht] at hz
      exact (sub_eq_zero.mp ht).trans (by simpa [← two_mul] using hz)
    · intro he'
      exfalso
      apply hv
      funext σ
      simpa [he',← two_mul] using hp σ
  · exact ⟨false,h,hs _,fun _ => rfl⟩

theorem combine_eigen (hf : Fixed e A) (hv : Eigen A t v) (a : Bool) :
    Eigen A t (combine e v a) := by
  have ho : A *ᵥ (v ∘ e) = t • (v ∘ e) := by
    calc
      _ = A.submatrix e e *ᵥ (v ∘ e) := by rw [hf]
      _ = _ := by
        rw [submatrix_mulVec_equiv,Function.comp_assoc,Equiv.self_comp_symm,Function.comp_id,hv]
        rfl
  rw [Eigen,combine,mulVec_add,mulVec_smul,hv,ho,smul_add,smul_comm t]

theorem combine_charged (he : ∀ σ, level σ ≠ 0 → level (e σ) ≠ 0)
    (hv : Charged 0 v) (a : Bool) : Charged 0 (combine e v a) := by
  intro σ hσ
  simp [combine,hv σ hσ,hv _ (he σ hσ)]

theorem combine_signed (he : ∀ σ, e (f σ) = f (e σ))
    {b : Bool} (hv : Signed f b v) (a : Bool) : Signed f b (combine e v a) := by
  intro σ
  simp only [combine,Pi.add_apply,Pi.smul_apply,Function.comp_apply,he,hv _,smul_eq_mul]
  ring

structure Parity (F : Frame n) where
  a : Bool
  b : Bool
  c : Bool
  allowed : F.useX = false → a = false

def Agrees {F : Frame n} (p : Parity F) (v : Wave (Fin n)) :=
  Signed F.x.motion p.a v ∧ Signed F.y.motion p.b v ∧ Signed (invert n) p.c v

theorem simultaneous (F : Frame n)
    (hx : Fixed F.x.motion A) (hy : Fixed F.y.motion A) (hc : Fixed (invert n) A)
    (hev : Eigen A t v) (hn : v ≠ 0) (hz : Charged 0 v) :
    ∃ (p : Parity F) (w : Wave (Fin n)), Eigen A t w ∧ w ≠ 0 ∧ Charged 0 w ∧ Agrees p w := by
  obtain ⟨a,na,ha,h⟩ := exists_sign F.x.turn hn
  obtain ⟨b,nb,hb,_⟩ := exists_sign F.y.turn na
  obtain ⟨c,nc,hc',_⟩ := exists_sign invert_turn nb
  have ht : F.useX = false → a = false := by
    intro ht
    apply h
    apply Equiv.ext; intro σ; funext i
    exact congrArg σ (F.neutral ht i)
  refine ⟨⟨a,b,c,ht⟩,_,combine_eigen hc (combine_eigen hy (combine_eigen hx hev a) b) c,
    nc,?_,combine_signed (e:=invert n) (f:=F.x.motion) (fun _ => rfl)
      (combine_signed F.commute ha b) c,
    combine_signed (e:=invert n) (f:=F.y.motion) (fun _ => rfl) hb c,hc'⟩
  have hz' := combine_charged (e:=F.x.motion) (fun σ => by rw [F.x.level_unchanged]; exact id) hz a
  have hz'' := combine_charged (e:=F.y.motion) (fun σ => by rw [F.y.level_unchanged]; exact id) hz' b
  exact combine_charged (e:=invert n) (fun σ => by rw [inverted_level,neg_ne_zero]; exact id) hz'' c

open scoped ComplexOrder in
theorem sector_test {l : Deck n} (h : valid l) (F : Frame n) (s : ℤ)
    (hs : ∀ (p : Parity F) (t : ℝ) (v : Wave (Fin n)),
      Eigen (operator (F.build l) + (s:ℂ) • (1 : Op (Fin n))) t v →
        v ≠ 0 → Charged 0 v → Agrees p v → 0 ≤ t) :
    (operator (F.build l) + (s:ℂ) • (1 : Op (Fin n))).PosSemidef := by
  have hh := scalar _ (F.valid_build h)
  refine check_magnetic (hh.2.add ?_) (hh.1.add_right ((Commute.one_right _).smul_right _)) ?_
  · simp [Matrix.IsHermitian,conjTranspose_smul]
  · intro t v hv hn hz
    obtain ⟨p,w,hw,nw,qw,sw⟩ := simultaneous F ((F.fix_x l).shift s) ((F.fix_y l).shift s)
      ((inversion _).shift s) hv hn hz
    exact hs p t w hw nw qw sw

end Tile
end Nematic
