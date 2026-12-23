# Quantum Nematic Order in the Two-Dimensional Spin-One Bilinear–Biquadratic Model

Consider a single layer of the two-dimensional square lattice $\mathbb Z^2$,
where each site carries a spin-one local Hilbert space $\mathbb C^3$ and every
undirected nearest-neighbor bond is counted once. With isotropic couplings
$J, K \in \mathbb R$ ($K > 0$), no spin anisotropy, and no external field, the
microscopic Hamiltonian is

$$
H = \sum_{\langle i, j \rangle}
  \bigl[J\,\mathbf S_i \cdot \mathbf S_j - K\,(\mathbf S_i \cdot \mathbf S_j)^2\bigr],
\qquad K > 0.
$$

Throughout the closed coupling interval $-1/2 \le J/K \le -979/2000$, both the
set of local limits of even periodic ground states and the set of
translation-invariant energy-density minimizers are nonempty, every even
periodic ground-state limit is a translation-invariant energy-density
minimizer, and in every state $\omega$ belonging to either class, quadrupolar
long-range order coexists with vanishing long-range spin correlations in the
**same state**:

$$
b_{\mathrm{tensor}}(\omega) \ge \frac{1}{250} > 0,
\qquad
\lim_{\|x\| \to \infty} \omega(S_0^a S_x^b) = 0
\quad (a, b \in \{0, 1, 2\}).
$$

Across the full open interval $-1 < J/K < 0$, the vanishing of distant spin
expectations extends to arbitrary two-sided local insertions
$\omega(D S_x^a F) \to 0$, and every weak cluster point of distant single-site
matrix units is central on local tests with a nonempty joint approximate
spectrum contained in the real symmetric uniaxial family
$(1 - p) I_3 / 3 + p\, n n^{\mathsf T}$ ($0 \le p \le 1$, $\|n\| = 1$). These
selection theorems hold both for finite-volume ground-state limits on arbitrary
connected infinite graphs of uniformly bounded degree and for all
translation-invariant energy-density minimizers on $\mathbb Z^2$.

**Order of limits.** For finite-box limits, we take an exact zero-temperature
ground state (allowing arbitrary mixtures) in each finite volume first, then
extract a subsequence converging on every fixed local word as the volume grows.
With the resulting infinite-volume state held fixed, we then take the large-box
quadrupole window limit or send the distant spin site to infinity (leaving
every finite set). When starting from a translation-invariant energy-density
minimizer, convergence from finite-volume ground states is not assumed.

[Independent specification](Challenge.lean) · [Proofs](Solution.lean) ·
[Proof guide](docs/Proof.md) · [Finite certificates](docs/Certificates.md) ·
[Module index](docs/Modules.md) · [Verification](docs/Verification.md) ·
[Metadata](formalization.yaml) · [Citation](CITATION.cff)

## Verified theorems

All eight comparison targets listed in [comparator.json](comparator.json) are
closed propositions in the `Nematic` namespace. The independent specification
in [Challenge.lean](Challenge.lean) imports only `Mathlib` and places a single
intentional `by sorry` placeholder at each target theorem. The proof side
starts from an independent copy of the model in
[Nematic/Model.lean](Nematic/Model.lean), assembles all eight proofs in
[Solution.lean](Solution.lean), never imports `Challenge.lean`, uses no
unfinished proofs, and depends solely on Lean's three standard axioms
(`propext`, `Classical.choice`, and `Quot.sound`).

| Theorem in `Challenge.lean` | Summary | Proof |
| --- | --- | --- |
| [`model_faithfulness`](Challenge.lean#L283) | Verifies Hermiticity and Casimir value $2$ of the Cartesian spin generators, matrix-unit formulas for $S^a S^b$ and $Q^{ab}$, simple geometry and degree bound $4$ of the periodic torus, Hermiticity of the finite-volume Hamiltonian, and equality of `score` with $-\mathrm{Re}\,\langle \psi, H \psi \rangle$. | [Solution](Solution.lean#L23) |
| [`nonvacuity`](Challenge.lean#L285) | For all real couplings $J, K$, constructs normalized finite-volume ground states, locally convergent subsequences on countable vertex sets, even periodic bulk limits on $\mathbb Z^2$, and translation-invariant energy-density minimizers. | [Solution](Solution.lean#L30) |
| [`periodic`](Challenge.lean#L287) | For $K > 0$ and $-1 < J/K < 0$, proves that every local limit of even periodic ground states (including mixed finite-volume ground states) is translation-invariant and minimizes the energy density. | [Solution](Solution.lean#L33) |
| [`bragg_intensity`](Challenge.lean#L289) | For every translation-invariant state on $\mathbb Z^2$, proves that `bragg ω` is nonnegative, is bounded above by every nonempty finite window average, and equals the limit of square-window averages as $L \to \infty$. | [Solution](Solution.lean#L36) |
| [`graph_selection`](Challenge.lean#L291) | For $K > 0$, $-1 < J/K < 0$, and every ground-state limit along a locally approximating sequence of finite graphs for a connected infinite graph, proves `Local`, `NoDipole`, vanishing spin two-point correlations, centrality of iterated remote limits, existence of weak cluster points, and uniaxiality of every remote joint law and joint approximate spectrum. | [Solution](Solution.lean#L39) |
| [`density_selection`](Challenge.lean#L293) | Proves the same `NoDipole`, vanishing spin correlations, weak cluster-point structure, and uniaxial remote joint law and approximate spectrum for every bulk limit or translation-invariant energy-density minimizer on $\mathbb Z^2$ over $-1 < J/K < 0$. | [Solution](Solution.lean#L45) |
| [`graph_nonvacuity`](Challenge.lean#L295) | For every connected infinite simple graph of uniformly bounded degree and all $J, K \in \mathbb R$, constructs a locally approximating sequence of finite boxes and a local ground-state limit. | [Solution](Solution.lean#L53) |
| [`quantum_nematic`](Challenge.lean#L297) | For $K > 0$ and $-1/2 \le J/K \le -979/2000$, proves nonemptiness of both square-lattice state classes and shows that every state in either class minimizes the energy density, satisfies $b_{\mathrm{tensor}} \ge 1/250 > 0$ with square-window convergence, and obeys `NoDipole` and vanishing spin two-point correlations simultaneously. | [Solution](Solution.lean#L57) |

## Reading the specification

We implement the Cartesian spin-one generators $`(S^a)_{bc} = -i \varepsilon_{abc}`$
using cyclic indices $a, b, c \in \mathrm{Fin}\,3 = \{0, 1, 2\}$. Writing $T$
for the two-site swap operator and $P = |\Omega\rangle\langle\Omega|$ with
$\Omega = \sum_a |aa\rangle$ (so $P^2 = 3P$), the negative single-bond energy
is $K I - J T + (K + J) P$.

| Component | Meaning |
| --- | --- |
| [Words, matrix units, and states](Challenge.lean#L29) | A `Word` is an ordered list of site-indexed matrix units $E_{ab}(x) = \lvert a\rangle\langle b\rvert_x$, with the empty word representing the identity. Every finite-volume matrix is a finite linear combination of words. `ensembles X` is the closed convex hull of pure-state moment tables on the full Hilbert space $(\mathbb C^3)^{\otimes \lvert X\rvert}$, and `Local` requires every finite restriction to belong to `ensembles X` with consistent moments on overlaps. |
| [Hamiltonian, `score`, and `Ground`](Challenge.lean#L76) | `hamiltonian J K E` sums $J\,\mathbf S_i \cdot \mathbf S_j - K(\mathbf S_i \cdot \mathbf S_j)^2$ once per edge in a simple bond set `E` with no additive energy shift. `score` is the bond sum of the negative bond energy `gain`, and `Ground` maximizes `score` over all of `ensembles X`. |
| [Periodic tori, `Bulk`, and `Minimizes`](Challenge.lean#L125) | `torus L` is the periodic square lattice of side length $m = L + 3$, with $2m^2$ undirected bonds. `Bulk` considers local limits along diverging sequences of even side lengths $m = 4, 6, \ldots$. `TI` imposes `Local` and translation invariance on all words, and `Minimizes` minimizes the per-site `densityEnergy` (summed over the two positive-direction bonds from the origin) among all `TI` states. |
| [Quadrupole tensor and `bragg`](Challenge.lean#L66) | The symmetric traceless quadrupole operators are $Q^{ab} = S^a S^b + S^b S^a - \frac{4}{3}\delta_{ab} I$. On a nonempty finite window $F \subset \mathbb Z^2$, `window ω F` averages $\sum_{a,b} \mathrm{Re}\,\omega(Q_x^{ab} Q_y^{ab})$ over $x, y \in F$ (counting all nine ordered pairs $(a, b)$, with no one-point subtraction), and `bragg ω` is the infimum over nonempty finite $F$. On square windows $B_m = \{0, \ldots, m-1\}^2$ ($m = L + 3$), `bragg_intensity` proves convergence of `window ω (square L)` to `bragg ω`. |
| [General graphs and `Approximates`](Challenge.lean#L94) | For an infinite connected simple graph $G$ on $V$, `Approximates G B` requires finite simple boxes `(B n)` that eventually separate any two distinct fixed vertices, eventually realize every edge of $G$, and maintain a uniform eventual degree bound at every fixed vertex (counting any extra finite-box edges). |
| [Remote limits, `Uniaxial`, and `AxialSpectrum`](Challenge.lean#L161) | Along any free ultrafilter $U \le \mathrm{cofinite}$ on $V$, `remote U ω w l` takes each remote matrix unit in `l` to infinity sequentially from right to left while keeping the local word `w` fixed. `Uniaxial` asserts membership in the closed convex hull of product tables $\eta(w) \prod_{i \in l} R_i$ with a single common real symmetric matrix $R = (1 - p) I_3 / 3 + p\, n n^{\mathsf T}$ ($0 \le p \le 1$, $\sum_a n_a^2 = 1$) in every remote factor. `AxialSpectrum` asserts that the set of joint approximate eigenvalues on normalized local vectors (measured by the sum of all nine squared residuals on a single vector) is nonempty and contained in this same uniaxial family. |
| [`NoDipole`](Challenge.lean#L199) | For every pair of local matrix polynomials $D, F$ and every spin component $a \in \{0, 1, 2\}$, $\omega(D S_x^a F) \to 0$ along the `cofinite` filter as $x$ leaves every finite subset of $V$. |

In standard tensor notation, the Bragg weight established in `bragg_intensity`
and `quantum_nematic` is

$$
Q^{ab} = S^a S^b + S^b S^a - \frac{4}{3}\delta_{ab} I,
\qquad
b_{\mathrm{tensor}}(\omega)
  = \lim_{m \to \infty} \sum_{a, b}
    \omega\!\left[\left(\frac{1}{|B_m|} \sum_{x \in B_m} Q_x^{ab}\right)^2\right].
$$

Internally, the proof works with the normalized correlation kernel
$q(x) = \frac{1}{20}\sum_{a,b} \mathrm{Re}\,\omega(Q_0^{ab} Q_x^{ab})$, which
satisfies $q(0) = 1/3$, and proves that its zero-momentum spectral weight is at
least $1/5000$, yielding $b_{\mathrm{tensor}}(\omega) \ge 20 / 5000 = 1/250$.

## How the proof works

The formalization combines two largely independent arguments that meet in
[Solution.lean](Solution.lean#L57):

1. **Sign structure, remote conditioning, and uniaxial selection (`-1 < J/K < 0`).**
   When $-J > 0$ and $K + J > 0$, both elementary bond transitions (swapping two
   colors and changing an equal-color pair) have positive weights and preserve
   color parities. On finite approximating graphs, variational comparison
   against nonnegative amplitudes controls phase misalignment along paths of
   elementary transitions, yielding nonnegativity of two-site equal-color and
   three-site cyclic matrix-unit expectations in every common real orthogonal
   basis. Conditioning at infinity with averages of distant Hermitian
   involutions preserves the closed cone of asymptotically ground-energy limits;
   Krein–Milman extreme points factorize across remote sites, and the two- and
   three-site sign inequalities force each extreme remote matrix to be real
   symmetric with equal lower eigenvalues, i.e. $(1 - p) I_3 / 3 + p\, n n^{\mathsf T}$.
   Averaging back eliminates all antisymmetric dipole insertions (`NoDipole`)
   and constrains the joint approximate spectrum (`AxialSpectrum`), whose
   nonemptiness follows from extreme points of normalized local probes. On
   $\mathbb Z^2$, packing disjoint local perturbations at positive density
   extends these selection theorems directly to all translation-invariant
   energy-density minimizers without assuming convergence from finite ground
   states.
2. **Reflection positivity, infrared budget, and certified finite inequalities (`-1/2 <= J/K <= -979/2000`).**
   For $K + 2J \ge 0$ and $-J \ge 0$, bond-centered torus reflection positivity
   produces finite-volume Gaussian domination for arbitrary real one-site
   operators. Applying weak two-outcome local measurements at positive density
   and differentiating at zero strength transfers this estimate to a first-moment
   susceptibility bound for every translation-invariant density minimizer.
   Contracting over all nine quadrupole components yields an infrared bound in
   momentum space controlled by the two static nearest-neighbor correlations
   $c = q(e_1)$ and $d = d(e_1)$ after point-group symmetrization (which
   preserves `bragg`). A sign-changing Fourier test polynomial $W$ majorized by
   a certified sum-of-squares polynomial $R$ isolates the zero-momentum weight
   via exact rotated-walk moments, giving an explicit linear infrared budget
   $B(u, w)$. Combining this budget with a width-3 variational strip trial state
   (with auxiliary dimension $11$, positive reset completion, and orthogonal
   two-site seam gates), two stationary local commutator identities, five
   certified integer Gram matrices on 6- and 9-site supports, and exact rational
   interpolation across the closed interval yields $S(W) - B \ge 1/5000$ and
   hence $b_{\mathrm{tensor}} \ge 1/250$.

See [docs/Proof.md](docs/Proof.md) for the complete mathematical roadmap,
[docs/Certificates.md](docs/Certificates.md) for the exact finite-inequality
certificates, and [docs/Modules.md](docs/Modules.md) for a dependency-ordered
index of all 279 Lean modules under `Nematic/`.

## Scope and background

Numerical optimization was used offline only to search for the trial tensor,
Fourier filter, and integer Gram candidates; every coefficient entering the
proof is stored directly as exact Lean integers and verified inside the Lean
kernel. No floating-point rounding assumption, external binary data file, or
external solver output is trusted during verification.

The formalization leaves the following questions outside its scope:

* **Coupling range:** quadrupolar long-range order is certified across
  $-1/2 \le J/K \le -979/2000$ (covering the neighborhood of the $SU(3)$
  point $J/K = -1/2$); wider intervals up to higher $J/K$, coupling-dependent
  stronger lower bounds, and endpoint dipole selection at $J/K = -1$ or $0$ are
  not claimed here.
* **State structure and positive temperature:** in the selection-only theorems
  over $-1 < J/K < 0$, the uniaxial family permits $p = 0$ and mixtures over
  multiple axes (nonzero quadrupolar order is established separately on
  $-1/2 \le J/K \le -979/2000$). Pure-state axis selection, pointwise
  convergence of quadrupolar two-point functions, and positive-temperature
  ordered phases are outside the scope of this formalization.

Background references consulted for context (none is assumed as a dependency):

* **D. Ueltschi (2013)**, *Random loop representations for quantum spin systems*,
  J. Math. Phys. **54**, 083301 ([DOI](https://doi.org/10.1063/1.4817865),
  [arXiv:1301.0811](https://arxiv.org/abs/1301.0811),
  [Section 7, Theorem 7.2](https://arxiv.org/pdf/1301.0811#page=37)): treats the
  spin-1 bilinear–biquadratic loop representation and proves low-temperature
  quadrupolar order in dimensions $d \ge 5$ for $0 \le -J \le K/2$.
* **K. Harada and N. Kawashima (2002)**, *Quadrupolar Order in Isotropic
  Heisenberg Models with Biquadratic Interaction*, Phys. Rev. B **65**, 052403
  ([DOI](https://doi.org/10.1103/PhysRevB.65.052403),
  [arXiv:cond-mat/0109431](https://arxiv.org/abs/cond-mat/0109431),
  [Figures 1–2](https://arxiv.org/pdf/cond-mat/0109431#page=2)): quantum Monte
  Carlo study of quadrupolar order in two dimensions; no numerical value enters
  any Lean statement or estimate.
* **B. Lees (2014)**, *Long-range order for the spin-1 Heisenberg model with a
  small antiferromagnetic interaction*, J. Math. Phys. **55**, 093303
  ([DOI](https://doi.org/10.1063/1.4895758),
  [arXiv:1406.1044](https://arxiv.org/abs/1406.1044), abstract consulted):
  background context on reflection positivity and small antiferromagnetic
  perturbations of the biquadratic model.

## Verification

Verification requires Lean 4.36.0 and the pinned Mathlib v4.36.0 specified in
[lean-toolchain](lean-toolchain) and [lake-manifest.json](lake-manifest.json),
together with Git, Bash, `elan`, and Python 3.10 or newer. From the repository
root, fetch the pinned Mathlib cache once and run the single-pass verification
and dual-kernel comparison scripts:

```sh
python3 -B scripts/check.py --manifest
export PATH="$HOME/.elan/bin:$PATH"
export LEAN_NUM_THREADS=1 LEAN_IMPORT_WORKERS=1 OMP_NUM_THREADS=1
export OPENBLAS_NUM_THREADS=1 MKL_NUM_THREADS=1 VECLIB_MAXIMUM_THREADS=1
export BLIS_NUM_THREADS=1 NUMEXPR_NUM_THREADS=1 PYTHONHASHSEED=0
lake exe cache get
VERIFY_JOBS=2 ./scripts/verify.sh
./scripts/compare.sh
```

The offline command `python3 -B scripts/check.py --manifest` checks the SHA-256
fingerprints of all Lean sources and verification support files against
[docs/verification/sources.sha256](docs/verification/sources.sha256) without
invoking Lean. [`scripts/verify.sh`](scripts/verify.sh) audits package metadata,
the canonical Apache-2.0 license text, pinned dependency checkouts, `module`
headers, file-size and line-count limits, prohibited tokens, and import-graph
reachability; performs a single clean build of all 281 project modules into an
empty temporary directory; checks [Axioms.lean](Axioms.lean) alongside eight
independently restated propositions in a fresh namespace; and executes
[`scripts/Interface.lean`](scripts/Interface.lean) to audit every local kernel
declaration. [`scripts/compare.sh`](scripts/compare.sh) re-checks all input and
compiled artifact digests from the verified build, exports fresh `Challenge` and
`Solution` environments via `leanexport`, writes a temporary configuration
enabling `con-ron --jobs=2 --verified` (keeping the committed
[comparator.json](comparator.json) free of `external_kernels`), and runs Lake
Comparator so that both `con-ron` and Lean's default kernel independently accept
all eight targets. See [docs/Verification.md](docs/Verification.md) for measured
timings, memory usage, platform details, and `PalomarSubmission` static-check
records.

## Provenance, licensing, and Palomar preflight

This standalone Lean 4.36.0 repository is authored and maintained by Kou Misaki
(Sakana AI, [ORCID 0009-0002-7439-7066](https://orcid.org/0009-0002-7439-7066))
and released under the [Apache License 2.0](LICENSE). Under the author's
research direction and specification review, OpenAI Codex designed and
implemented the Lean proofs, certificate checkers, verification scripts, and
documentation. Specific technical components were adapted from the author's
companion Apache-2.0 repositories: local state coordinates and character
orthogonality from [`square-xy-bec-lean`](https://github.com/takkyu2/square-xy-bec-lean)
(Palomar entry `PALOMAR-2026-12-19-000307`), bond-centered reflection arguments
and lane-reversal Gram verification from
[`square-xxz-lean`](https://github.com/takkyu2/square-xxz-lean) (building on the
block completion in [`honeycomb-neel-lean`](https://github.com/takkyu2/honeycomb-neel-lean)),
and the local interface diagnostic and audit harness from
[`square-interchange-lean`](https://github.com/takkyu2/square-interchange-lean).
The checks reported here constitute a local self-assessment and do not
constitute independent peer review.

Citation metadata is provided in [CITATION.cff](CITATION.cff), and
[formalization.yaml](formalization.yaml) follows Palomar's v0.4 layout (written
in the JSON subset of YAML so both YAML parsers and `scripts/check.py` read it
directly). The manual GitHub Actions workflow
[`.github/workflows/palomar-preflight.yml`](.github/workflows/palomar-preflight.yml)
invokes `PalomarRegistry/PalomarSubmission` on `palomar-standard-v1` to run a
mechanical preflight prior to registry submission (which requires the repository
to be public).
