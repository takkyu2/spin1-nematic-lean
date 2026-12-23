module

public import Mathlib.Analysis.CStarAlgebra.Classes
public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.Analysis.Matrix.Spectrum
public import Mathlib.Analysis.Normed.Algebra.MatrixExponential
public import Mathlib.Analysis.SpecialFunctions.Exponential
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.Convex.Topology
public import Mathlib.Analysis.Normed.Module.Convex
public import Mathlib.Analysis.Calculus.ContDiff.Deriv
public import Mathlib.GroupTheory.Perm.Sign
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.FunProp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.NoncommRing
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import Mathlib.Analysis.Matrix.Order
public import Mathlib.Analysis.Convex.KreinMilman
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.NormNum

/-!
# Spin-one bilinear–biquadratic model in the Cartesian basis

We work with unit lattice spacing and ℏ = 1, placing a three-dimensional Hilbert
space ℂ³ on each site. Each finite graph is given by choosing one orientation per
undirected edge, and states are encoded as moment functionals on ordered products
of single-site matrix units.
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace Nematic

/-- Three Cartesian colors, numbered cyclically starting at zero. -/
abbrev C := Fin 3
abbrev Ind := C × C
abbrev Mat := Matrix C C ℂ
abbrev Config (X : Type) := X → C
abbrev Wave (X : Type) := Config X → ℂ
abbrev Op (X : Type) := Matrix (Config X) (Config X) ℂ
abbrev Word (X : Type) := List (X × Ind)
abbrev Table (X : Type) := Word X → ℂ
abbrev Bonds (X : Type) := Finset (X × X)

instance (priority := high) configFintype (X : Type) [Fintype X] : Fintype (Config X) :=
  Pi.instFintype

def relabel {X Y : Type} (f : X → Y) (w : Word X) : Word Y :=
  w.map fun z => (f z.1, z.2)

/-- The matrix unit |a⟩⟨b| at site x, acting as the identity on all other sites. -/
def unitOp {X : Type} (x : X) (i : Ind) : Op X :=
  Matrix.of fun σ τ => if σ x = i.1 ∧ τ = Function.update σ x i.2 then 1 else 0

def wordOp {X : Type} [Fintype X] (w : Word X) : Op X :=
  (w.map fun z => unitOp z.1 z.2).prod

def mass {X : Type} [Fintype X] (ψ : Wave X) : ℝ := ∑ σ, ‖ψ σ‖ ^ 2

def ev {X : Type} [Fintype X] (ψ : Wave X) (A : Op X) : ℂ :=
  ∑ σ, conj (ψ σ) * A.mulVec ψ σ

def pureMoments {X : Type} [Fintype X] (ψ : Wave X) (w : Word X) : ℂ :=
  ev ψ (wordOp w)

/-- All mixtures of normalized state vectors on the full finite-volume Hilbert space. -/
def ensembles (X : Type) [Fintype X] : Set (Table X) :=
  closedConvexHull ℝ {m | ∃ ψ : Wave X, mass ψ = 1 ∧ m = pureMoments ψ}

/-- Every finite restriction lies in the local state space, with consistent moments on overlaps. -/
def Local {V : Type} (ω : Table V) : Prop :=
  ∀ (X : Type) [Fintype X] (f : X ↪ V), (fun w => ω (relabel f w)) ∈ ensembles X

/-- Cartesian spin-one generators, (Sᵃ)ᵦ𝚌 = −i εₐᵦ𝚌. -/
def spin (a : C) : Mat :=
  Matrix.single (a+2) (a+1) Complex.I - Matrix.single (a+1) (a+2) Complex.I

def quad (a b : C) : Mat :=
  spin a * spin b + spin b * spin a - (if a = b then (4/3 : ℂ) else 0) • (1 : Mat)

def put {X : Type} (x : X) (A : Mat) : Op X :=
  ∑ i : Ind, A i.1 i.2 • unitOp x i

def dotSpin {X : Type} [Fintype X] (x y : X) : Op X :=
  ∑ a, put x (spin a) * put y (spin a)

/-- Physical Hamiltonian with no additive energy shift; each undirected bond is counted once. -/
def hamiltonian {X : Type} [Fintype X] (J K : ℝ) (E : Bonds X) : Op X :=
  ∑ e ∈ E, ((J : ℂ) • dotSpin e.1 e.2 - (K : ℂ) • dotSpin e.1 e.2 ^ 2)

/-- Negative of the physical energy on one bond, written in matrix-unit coordinates. -/
def gain {X : Type} (J K : ℝ) (m : Table X) (x y : X) : ℝ :=
  K * (m []).re + ∑ a : C, ∑ b : C,
    (-J * (m [(x,a,b),(y,b,a)]).re + (K+J) * (m [(x,a,b),(y,a,b)]).re)

def score {X : Type} (J K : ℝ) (E : Bonds X) (m : Table X) : ℝ :=
  ∑ e ∈ E, gain J K m e.1 e.2

def Simple {X : Type} (E : Bonds X) : Prop :=
  ∀ e ∈ E, e.1 ≠ e.2 ∧ e.swap ∉ E

def Ground {X : Type} [Fintype X] (J K : ℝ) (E : Bonds X) (m : Table X) : Prop :=
  m ∈ ensembles X ∧ ∀ n ∈ ensembles X, score J K E n ≤ score J K E m

/-- Finite approximating graph whose map p labels sites of V inside the finite vertex set X. -/
structure Box (V : Type) where
  X : Type
  finite : Fintype X
  p : V → X
  edges : Bonds X

attribute [instance] Box.finite

def incident {X : Type} (E : Bonds X) (x : X) :=
  E.filter fun e => e.1 = x ∨ e.2 = x

def Approximates {V : Type} (G : SimpleGraph V) (B : ℕ → Box V) : Prop :=
  (∀ n, Simple (B n).edges) ∧
  (∀ x y, ∀ᶠ n in atTop, (B n).p x = (B n).p y → x = y) ∧
  (∀ x y, G.Adj x y → ∀ᶠ n in atTop,
    ((B n).p x, (B n).p y) ∈ (B n).edges ∨ ((B n).p y, (B n).p x) ∈ (B n).edges) ∧
  ∃ d : ℕ, ∀ x, ∀ᶠ n in atTop, (incident (B n).edges ((B n).p x)).card ≤ d

/-- Local limit of zero-temperature finite-volume ground states along an approximating sequence. -/
def Limit {V : Type} (J K : ℝ) (B : ℕ → Box V) (ω : Table V) : Prop :=
  ∃ m : ∀ n, Table (B n).X, (∀ n, Ground J K (B n).edges (m n)) ∧
    Tendsto (fun n w => m n (relabel (B n).p w)) atTop (𝓝 ω)

abbrev Cell := ℤ × ℤ
abbrev Coord (L : ℕ) := ZMod (L + 3)
abbrev Site (L : ℕ) := Coord L × Coord L
abbrev State := Table Cell

def step (a : Bool) : Cell := if a then (0, 1) else (1, 0)
def project (L : ℕ) (x : Cell) : Site L := (x.1, x.2)

abbrev torus (L : ℕ) : Box Cell where
  X := Site L
  finite := inferInstance
  p := project L
  edges := Finset.univ.image fun z : Site L × Bool => (z.1, z.1 + project L (step z.2))

def Bulk (J K : ℝ) (ω : State) : Prop :=
  ∃ L : ℕ → ℕ, Tendsto L atTop atTop ∧ (∀ n, Even (L n + 3)) ∧ Limit J K (torus ∘ L) ω

def TI (ω : State) : Prop :=
  Local ω ∧ ∀ x : Cell, ∀ w, ω (relabel (x + ·) w) = ω w

def densityEnergy (J K : ℝ) (ω : State) : ℝ := -∑ a, gain J K ω 0 (step a)

def Minimizes (J K : ℝ) (ω : State) : Prop :=
  TI ω ∧ ∀ η, TI η → densityEnergy J K ω ≤ densityEnergy J K η

def two {X : Type} (ω : Table X) (x y : X) (A B : Mat) : ℂ :=
  ∑ i : Ind, ∑ j : Ind, A i.1 i.2 * B j.1 j.2 * ω [(x,i),(y,j)]

def tensor (ω : State) (x y : Cell) : ℝ :=
  ∑ a : C, ∑ b : C, (two ω x y (quad a b) (quad a b)).re

def window (ω : State) (F : Finset Cell) : ℝ :=
  (∑ x ∈ F, ∑ y ∈ F, tensor ω x y) / (F.card : ℝ)^2

def square (L : ℕ) : Finset Cell :=
  Finset.univ.image (fun x : Site L => ((x.1.val : ℤ), (x.2.val : ℤ)))

/-- Infimum of the tensor average over nonempty finite windows; square-window convergence is proved below. -/
def bragg (ω : State) := sInf {r | ∃ F : Finset Cell, F.Nonempty ∧ r = window ω F}

abbrev Joint (V : Type) := Word V → List Ind → ℂ

/-- The leading word is a local test; each subsequent matrix unit is sent to infinity
separately, from right to left, along the same ultrafilter. -/
def remote {V : Type} (U : Ultrafilter V) (ω : Table V) (w : Word V) : List Ind → ℂ
  | [] => ω w
  | i::l => limUnder (U : Filter V) (fun x => remote U ω (w ++ [(x,i)]) l)

def axis (p : ℝ) (n : C → ℝ) (i : Ind) : ℂ :=
  ↑((if i.1=i.2 then (1-p)/3 else 0) + p * n i.1 * n i.2)

/-- Joint moment arrays in the closed convex hull of products with one common uniaxial matrix. -/
def Uniaxial {V : Type} (M : Joint V) : Prop :=
  M ∈ closedConvexHull ℝ {N : Joint V | ∃ (η : Table V) (p : ℝ) (n : C → ℝ),
    Local η ∧ p ∈ Set.Icc (0 : ℝ) 1 ∧ (∑ i, n i ^ 2) = 1 ∧
      ∀ w l, N w l = η w * (l.map (axis p n)).prod}

/-- Moments of a remote limit on the vector obtained by applying a finite-volume matrix D. -/
def tested {V X : Type} [Fintype X] (M : Joint V) (f : X ↪ V) (D : Op X) (l : List Ind) : ℂ :=
  ∑ σ, ∑ τ, (Dᴴ * D) σ τ * M
    (relabel f (Finset.univ.toList.flatMap fun x => [(x,σ x,τ x)])) l

def residual (z : List Ind → ℂ) (r : Ind → ℂ) : ℝ :=
  ∑ i, (z [i.swap,i] - conj (r i) * z [i] - r i * z [i.swap] + conj (r i) * r i * z []).re

/-- Joint approximate eigenvalues on normalized local vectors, measured by the sum
of the nine squared residuals on a single vector. -/
def ApproxValue {V : Type} (M : Joint V) (r : Ind → ℂ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ (X : Type) (h : Fintype X) (f : X ↪ V) (D : Op X),
    let z := @tested V X h M f D
    z [] = 1 ∧ residual z r < ε

def AxialSpectrum {V : Type} (M : Joint V) : Prop :=
  (∃ r, ApproxValue M r) ∧ ∀ r, ApproxValue M r →
    ∃ (p : ℝ) (n : C → ℝ), p ∈ Set.Icc (0:ℝ) 1 ∧ (∑ i, n i ^ 2) = 1 ∧ r = axis p n

abbrev PolynomialOp (V : Type) := List (ℂ × Word V)

def insertion {V : Type} (ω : Table V) (D F : PolynomialOp V) (x : V) (A : Mat) : ℂ :=
  (D.map fun d => (F.map fun f => d.1 * f.1 *
    ∑ i : Ind, A i.1 i.2 * ω (d.2 ++ [(x,i)] ++ f.2)).sum).sum

def NoDipole {V : Type} (ω : Table V) : Prop :=
  ∀ (D F : PolynomialOp V) (a : C), Tendsto (fun x => insertion ω D F x (spin a)) cofinite (𝓝 0)

/-- Cartesian spin algebra, quadrupole convention, simple torus geometry,
Hermiticity, and equality of the physical and variational energies. -/
def ModelFaithfulness : Prop :=
  (∀ a : C, (spin a)ᴴ = spin a) ∧ (∑ a : C, spin a * spin a) = (2 : Mat) ∧
  (∀ a b : C, spin a * spin b = (if a=b then (1 : Mat) else 0) - Matrix.single b a 1 ∧
    quad a b = (if a=b then (2/3 : ℂ) else 0) • (1 : Mat) -
      Matrix.single a b 1 - Matrix.single b a 1) ∧
  (∀ L, Simple (torus L).edges ∧ (torus L).edges.card = (L+3)^2 * 2 ∧
    (square L).card = (L+3)^2 ∧ ∀ x, (incident (torus L).edges x).card ≤ 4) ∧
  ∀ (X : Type) [Fintype X] (E : Bonds X), Simple E → ∀ J K : ℝ,
    (hamiltonian J K E).IsHermitian ∧
    ∀ ψ, score J K E (pureMoments ψ) = -(ev ψ (hamiltonian J K E)).re

/-- Existence of finite ground states, local limit subsequences, bulk limits, and density minimizers. -/
def Nonvacuity : Prop :=
  ∀ J K : ℝ, (∀ (X : Type) [Fintype X] (E : Bonds X),
    ∃ ψ, mass ψ = 1 ∧ Ground J K E (pureMoments ψ)) ∧
    (∀ (V : Type) [Countable V] (B : ℕ → Box V),
      ∃ (u : ℕ → ℕ) (ω : Table V), StrictMono u ∧ Limit J K (B ∘ u) ω) ∧
    (∃ ω, Bulk J K ω) ∧ (∃ ω, Minimizes J K ω)

/-- Every local limit of even periodic ground states is a translation-invariant energy-density minimizer. -/
def Periodic : Prop :=
  ∀ J K : ℝ, 0 < K → -1 < J/K → J/K < 0 → ∀ ω, Bulk J K ω → Minimizes J K ω

/-- Nonnegativity, variational characterization, and square-window convergence of the tensor Bragg weight. -/
def BraggIntensity : Prop :=
  ∀ ω, TI ω → 0 ≤ bragg ω ∧ (∀ F : Finset Cell, F.Nonempty → bragg ω ≤ window ω F) ∧
    Tendsto (fun L => window ω (square L)) atTop (𝓝 (bragg ω))

/-- Weak cluster points on two-sided local tests; any scalar cluster point
is a uniaxial matrix (allowing the isotropic case p = 0). -/
def WeakAxes {V : Type} (ω : Table V) : Prop :=
  (∃ R : Word V → Ind → Word V → ℂ,
    MapClusterPt R cofinite (fun x w i v => ω (w ++ [(x,i)] ++ v))) ∧
  ∀ R : Word V → Ind → Word V → ℂ,
    MapClusterPt R cofinite (fun x w i v => ω (w ++ [(x,i)] ++ v)) →
    (∃ U : Ultrafilter V, (U : Filter V) ≤ cofinite ∧ Uniaxial (remote U ω) ∧
      AxialSpectrum (remote U ω) ∧ ∀ w i v, R w i v = remote U ω (w ++ v) [i]) ∧
    ∀ r : Ind → ℂ, (∀ w i v, R w i v = ω (w ++ v) * r i) →
      ∃ (p : ℝ) (n : C → ℝ), p ∈ Set.Icc (0:ℝ) 1 ∧ (∑ i, n i ^ 2) = 1 ∧ r = axis p n

/-- Dipole vanishing, centrality, and uniaxial selection on connected infinite graphs,
formulated on local tests and all iterated remote moments. -/
def GraphSelection : Prop :=
  ∀ (V : Type) [Infinite V] (G : SimpleGraph V) (B : ℕ → Box V) (J K : ℝ) (ω : Table V),
    G.Connected → Approximates G B → 0 < K → -1 < J/K → J/K < 0 → Limit J K B ω →
    Local ω ∧ WeakAxes ω ∧ NoDipole ω ∧
    (∀ x : V, ∀ a b, Tendsto (fun y => two ω x y (spin a) (spin b)) cofinite (𝓝 0)) ∧
    ∀ U : Ultrafilter V, (U : Filter V) ≤ cofinite →
      Uniaxial (remote U ω) ∧ AxialSpectrum (remote U ω) ∧ ∀ w v i l,
        Tendsto (fun x => remote U ω (w ++ [(x,i)] ++ v) l) U
          (𝓝 (remote U ω (w ++ v) (i::l)))

/-- Dipole vanishing and uniaxial selection for every square-lattice density minimizer,
whether or not it arises from periodic ground states. -/
def DensitySelection : Prop :=
  ∀ (J K : ℝ) (ω : State), 0 < K → -1 < J/K → J/K < 0 →
    Bulk J K ω ∨ Minimizes J K ω →
    NoDipole ω ∧ (∀ x : Cell, ∀ a b,
      Tendsto (fun y => two ω x y (spin a) (spin b)) cofinite (𝓝 0)) ∧
    WeakAxes ω ∧ ∀ U : Ultrafilter Cell, (U : Filter Cell) ≤ cofinite →
      Uniaxial (remote U ω) ∧ AxialSpectrum (remote U ω)

/-- Every connected infinite graph of uniformly bounded degree admits approximating ground-state limits. -/
def GraphNonvacuity : Prop :=
  ∀ (V : Type) [Infinite V] (G : SimpleGraph V), G.Connected →
    (∃ d : ℕ, ∀ x (s : Finset V), (∀ y ∈ s, G.Adj x y) → s.card ≤ d) →
    ∀ J K : ℝ, ∃ (B : ℕ → Box V) (ω : Table V),
      Approximates G B ∧ Limit J K B ω ∧ Local ω

/-- Coexistence of quadrupolar order and vanishing spin correlations on ℤ²,
taking finite ground states first, then local limits, and finally the window and remote limits. -/
def QuantumNematic : Prop :=
  ∀ J K : ℝ, 0 < K → -1/2 ≤ J/K → J/K ≤ -979/2000 →
    (∃ ω, Bulk J K ω) ∧ (∃ ω, Minimizes J K ω) ∧
    ∀ ω, Bulk J K ω ∨ Minimizes J K ω → Minimizes J K ω ∧
      1/250 ≤ bragg ω ∧ 0 < bragg ω ∧
      Tendsto (fun L => window ω (square L)) atTop (𝓝 (bragg ω)) ∧
      NoDipole ω ∧ ∀ a b, Tendsto (fun x => two ω 0 x (spin a) (spin b)) cofinite (𝓝 0)

end Nematic
