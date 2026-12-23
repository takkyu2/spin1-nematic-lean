# Finite-Inequality Certificates for Quadrupolar Order

[Overview](../README.md) · [Proof guide](Proof.md) ·
[Module index](Modules.md) · [Verification](Verification.md)

Write $j = J/K$ and $\eta = 1 + 2j$. Throughout the closed interval
$0 \le \eta \le 21/1000$ (equivalently $-1/2 \le J/K \le -979/2000$), the goal
of the finite-certificate layer is to prove

$$
S(W) - B \ge \frac{1}{5000}
$$

for every point-group-symmetrized translation-invariant energy-density minimizer,
where $S$ is the static spectral functional for $q(x)$, $c = q(e_1)$ and
$d = d(e_1)$ are the nearest-neighbor correlations from
[Section 5 of the proof guide](Proof.md#nine-component-contraction-and-fourier-representation),
$u = -j(c - d)$, and $w = (1 + j)(c + d)$. Every finite decimal below denotes
an exact rational number checked in Lean.

| Certified component | Mathematical inequality | Lean entry point |
| --- | --- | --- |
| Sign-changing Fourier test, autocorrelation majorants, and rotated walks | Uniform upper bound $M(H_n W) \le B(u, w)$ for all $n \in \mathbb N$ | [FilterBound](../Nematic/FilterBound.lean) |
| Width-3 variational strip with reset completion and orthogonal seam gates | $5c + 3\eta d \ge 0.7594835284 + 0.1754673210\,\eta$ | [Witness](../Nematic/Witness.lean) |
| Five signed integer Gram certificates on 6- and 9-site supports | Lower bounds $L_0 \ge -0.757400$ and $L_1 \ge -0.883200$ | [Order](../Nematic/Order.lean) |
| Local commutator identities, charge totals, and coupling interpolation | $S(W) - B \ge 1/5000$ across $0 \le \eta \le 21/1000$ | [Charges](../Nematic/Charges.lean) · [Interval](../Nematic/Interval.lean) |

## 1. Sign-changing Fourier test polynomial and infrared budget

Grouping the coefficients of `window` in [FilterData](../Nematic/FilterData.lean)
(where both `window` and `major` are stored with common denominator $10^{18}$)
by square-lattice point-group orbits gives the exact expansion of $S(W)$ below.
Every orbit sum of `window` is an exact multiple of $10^7$, reducing to the
common denominator $10^{11}$ used in [Eight](../Nematic/Eight.lean) (including
the on-site value $q(0) = 1/3$). `charged` in [Charges](../Nematic/Charges.lean)
and `window_eval` in [Eight](../Nematic/Eight.lean) identify this expression
directly from two-site matrix-unit expectations.

| Orbit representative | Numerator (denominator $10^{11}$) |
| --- | ---: |
| $(0, 0)$ | `6071226903` |
| $(1, 0)$ | `19772528971` |
| $(1, 1)$ | `17311470046` |
| $(2, 0)$ | `12431590325` |
| $(2, 1)$ | `21336935551` |
| $(2, 2)$ | `6636186587` |
| $(3, 0)$ | `5742736816` |
| $(3, 1)$ | `9267664950` |
| $(4, 0)$ | `1429659851` |

We verify $W(1) \le 1$, $W \le R$, and $0 \le R \le 1.000001$, where $R$ is the
trigonometric polynomial `major` (stored with denominator $10^{18}$, matching
the expanded scale of $W$). [AutoCorrelation](../Nematic/AutoCorrelation.lean)
and [Majorize](../Nematic/Majorize.lean) certify coefficient identities of the
form

$$
p + e = v + a\,\delta_0 + \sum_i t_i * \widetilde{t}_i,
\qquad
\sum_x |e_x| \le a,
$$

where $\widetilde{t}_i(x) = t_i(-x)$. Because the Fourier polynomial of each
autocorrelation $t_i * \widetilde{t}_i$ is a squared modulus, this identity
proves $p(k) \ge v(k)$ pointwise across the entire Brillouin zone.
[FilterSign](../Nematic/FilterSign.lean) certifies $R \ge 0$ using 22 squares
and $R - W \ge 0$ using 8 squares, while [FilterCap](../Nematic/FilterCap.lean)
certifies $1.000001 - R \ge 0$ using 5 squares, leaving no unverified rounding
error.

Coefficient lists are compared via `Ledger.code` in [Ledger](../Nematic/Ledger.lean),
which evaluates $\sum_i a_i b^i$ at base $b = 2^{80}$ (with the origin shifted
to index $528$) while checking that the $\ell^1$ norm of the coefficient
difference is strictly smaller than $b$. `Ledger.congr` proves injectivity of
this exact radix encoding; no hash approximation is used.

### Singular kernel envelope and walk remainders

Set $\gamma = (\cos k_1 + \cos k_2)/2$ and $x = 1 - \gamma$.
[Tangent](../Nematic/Tangent.lean) proves the pointwise upper bound

$$
\sqrt{\frac{3}{4} D D_{u, w}} \le 4 \sqrt{x}\,\bigl(A + u L + w H\bigr),
$$

where

$$
A = \frac{1 - x/7}{5},
\qquad
P = \frac{15}{16}\left(1 + \frac{x}{7} + \frac{x^2}{49} + \frac{x^3}{245}\right),
\qquad
L = x P,
\qquad
H = (1 + \gamma) P.
$$

Let $b_n = \binom{2n}{n} / 4^n$ and $T_m = \sum_{n < m} b_n \gamma^n$.
[RootPoly](../Nematic/RootPoly.lean) and [Singularity](../Nematic/Singularity.lean)
show that $4 H_n \sqrt{x} \le T_{2N+1}$ holds everywhere on the Brillouin zone
(including zero momentum) whenever $n \le 2N + 1$.

In [Remainder](../Nematic/Remainder.lean), fixing $i = 192$ and setting
$E_i = b_{2i} b_i^2$, we prove that for every $j' \ge i$,

$$
0 \le T_{2j'+1} - T_{2i},
\qquad
\mathcal I(T_{2j'+1} - T_{2i}) \le (2i + 2) E_i,
\qquad
\mathcal I\bigl((T_{2j'+1} - T_{2i}) x\bigr) \le E_i.
$$

With $r = 1.000001$, [Budget](../Nematic/Budget.lean) checks the three exact
inequalities

$$
\begin{aligned}
\mathcal I(T_{384} R A) + (2i + 2) E_i\, r / 5 &\le 0.05102726, \\
\mathcal I(T_{384} R L) + E_i\, r \cdot 21 / 16 &\le 0.0284435, \\
\mathcal I(T_{384} R H) + (2i + 2) E_i\, r \cdot 15 / 8 &\le 0.4655827.
\end{aligned}
$$

Because $u, w \ge 0$, weighting these three bounds by $1, u, w$ yields the
$n$-independent infrared budget $B$ (choosing $j' = i + n$ for each $n$).

Each finite moment $\mathcal I(\gamma^n \cos(k \cdot x))$ is evaluated exactly
in [Walks](../Nematic/Walks.lean) via rotated one-dimensional simple random
walks: letting $N_n(a)$ be the number of $n$-step $\pm 1$ walks summing to $a$,

$$
\mathcal I\bigl(\gamma^n \cos(k \cdot x)\bigr)
  = \frac{N_n(x_1 + x_2)\, N_n(x_1 - x_2)}{4^n}.
$$

[IntegerWalk](../Nematic/IntegerWalk.lean), [BudgetNum](../Nematic/BudgetNum.lean),
and [Prices](../Nematic/Prices.lean) clear all denominators,
[FoldPrice](../Nematic/FoldPrice.lean) folds the five powers $\gamma^d$
($0 \le d \le 4$) over point-group orbits, and
[FilterSums](../Nematic/FilterSums.lean) verifies the exact integer inequalities.

## 2. Width-3 variational strip state

To obtain an explicit affine lower bound on the ground-state energy density
across $\eta \ge 0$, we construct a translation-invariant variational state from
independent width-3 strips coupled across their seams by disjoint orthogonal
two-site gates. All exact integer tensor entries, stationary weights, and
precomputed contraction receipts are stored directly in
[StripData](../Nematic/StripData.lean) and checked inside Lean; no external data
file is read during verification.

Each column has $3^3 = 27$ physical spin configurations $s$ and auxiliary bond
dimension $11$. Given the integer tensor $T_{asb}$, nonnegative integer weights
$p_a$ with $M = 2^{51} = \sum_a p_a$, and denominator $N = M^2 + 2^{67}$,
writing $T_s = (T_{asb})_{a,b}$, `Input.Exact` in [Reset](../Nematic/Reset.lean)
verifies

$$
R_{\mathrm{strip}} = N I - \sum_s T_s T_s^{\mathsf T},
\qquad
Z = N\,\mathrm{diag}(p) - \sum_s T_s^{\mathsf T} \mathrm{diag}(p) T_s,
\qquad
q_* = \mathrm{tr}\, Z = \sum_a p_a (R_{\mathrm{strip}})_{aa} > 0,
$$

together with symmetry and diagonal dominance
$`\sum_b |(R_{\mathrm{strip}})_{ab}| \le 2 (R_{\mathrm{strip}})_{aa}`$ (and the
same for $Z$). [Diagonal](../Nematic/Diagonal.lean) extracts real Gram
factorizations from diagonal dominance, and the completed column transfer kernel

$$
\mathcal K_{asb, ctd}
  = \frac{T_{asb} T_{ctd} + \mathbf 1_{\{s = t = 000\}} (R_{\mathrm{strip}})_{ac} Z_{bd} / q_*}{N}
$$

is proved in [Completed](../Nematic/Completed.lean) to be trace-preserving with
exact stationary distribution $p / M$. This positive reset channel absorbs all
integer rounding discrepancies into a strictly valid quantum trial state.

[Chain](../Nematic/Chain.lean) and [Rows](../Nematic/Rows.lean) build finite
arrays of independent strips, and [Seams](../Nematic/Seams.lean) applies
disjoint two-site orthogonal gates across opposing seam sites using
$t = 492099 / 10^7$, $e = |00\rangle$, and $v = |11\rangle + |22\rangle$:

$$
U = I + \frac{2t}{1 + 2t^2}
    \Bigl[v e^{\mathsf T} - e v^{\mathsf T} - t\,(2 e e^{\mathsf T} + v v^{\mathsf T})\Bigr],
$$

with cleared integer denominator $g = 10^{14} + 2 \cdot 492099^2 = 100484322851602$. Orthogonality is verified in
[GateEval](../Nematic/GateEval.lean) and [Witness](../Nematic/Witness.lean).
Width 3 is purely the spatial period of the variational trial state; the target
model remains the single-layer two-dimensional square lattice.

[Marginals](../Nematic/Marginals.lean) and [SixBonds](../Nematic/SixBonds.lean)
contract the seam gates and count the three horizontal and three vertical bonds
per period; [Tables](../Nematic/Tables.lean) and
[Receipts](../Nematic/Receipts.lean) verify that the one- and two-column
contraction tables agree exactly with the completed transfer kernel; and
[Restrict](../Nematic/Restrict.lean) controls the boundary error on finite
squares by $4 B / (L + 3)$ (where $B = \mathrm{bondBound}$ bounds each
single-bond gain in modulus) to take the thermodynamic limit.
Writing $`d_*`$ for the common denominator and $`t_*, p_*`$ for the six-bond swap
and pair-projector numerators, [Trial](../Nematic/Trial.lean) and
[Witness](../Nematic/Witness.lean) verify

$$
12 \cdot 7594835284\, d_* \le 10^{10} (t_* + p_* - 4 d_*),
\qquad
12 \cdot 1754673210\, d_* \le 10^{10} (p_* - t_*),
$$

which gives, for every $\eta \ge 0$ and every symmetrized density minimizer at
that coupling $\eta$,

$$
D_\eta := 5c + 3\eta d - (0.7594835284 + 0.1754673210\,\eta) \ge 0.
$$

## 3. Local commutator identities and five certified integer Gram patches

### Stationarity and patch allocation

In [Stationary](../Nematic/Stationary.lean), density minimization (via the
first-moment bound over $-1/2 \le j \le 0$) implies $\mathrm{Re}\,\omega(H F - F H) = 0$
for every finitely supported operator $F$.
[Vocabulary](../Nematic/Vocabulary.lean) chooses the three-site operators
$F = T_{0, e_1} P_{0, z}$ for $z = e_2$ (`bentWord`) and $z = -e_1$
(`lineWord`). Collecting all bonds incident to the three sites involves 10 and
11 sites respectively, while disjoint bonds cancel, so every term in the
expanded commutator has support on at most 4 sites, yielding the two exact
stationarity identities

$$
j\,\mathrm{bentT} - (1 + j)\,\mathrm{bentP} = 0,
\qquad
j\,\mathrm{lineT} - (1 + j)\,\mathrm{lineP} = 0.
$$

[Charges](../Nematic/Charges.lean) assembles the two-site and commutator terms
into two integer rows `mainRow` and `changeRow` over common denominator
$D = 60{,}000{,}000{,}000{,}000$, defining real expectations $L_0$ and $L_1$.
Each word is mapped by translations, reflections, and axis exchanges onto five
local patches. `aligned` in [Geometry](../Nematic/Geometry.lean) verifies the
correspondence between indexed patch entries and lattice words, and `factor` in
[TileFrame](../Nematic/TileFrame.lean) records the product of the factor $2$
from symmetrizing each word with its adjoint and the number of spatial
symmetries summed on the patch.

Local site indices for each `Patch*` module are laid out below (origin at bottom-left,
$+x$ to the right, $+y$ upward; dots mark excluded sites):

```text
Tail         Square       Fork         Rect         Star
. . 7 8 .    6 7 8        . 7 . 8 .    . . .        . 5 . .
2 3 4 5 6    3 4 5        2 3 4 5 6    3 4 5        1 2 3 4
. . 0 1 .    0 1 2        . 0 . 1 .    0 1 2        . 0 . .
```

In the table below, $m$ is the number of orbit representatives, $h$ is the
number of joint parity sectors, $f$ is `factor`, $\sigma$ is the integer
diagonal shift certified for positivity, $\tau$ is the per-entry Gram residual
tolerance, and the final column is the physical lower bound $-\sigma / (f D)$.

| Row | Patch | Sites | $m$ | $h$ | $f$ | $\sigma$ | $\tau$ | Lower bound |
| --- | --- | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| $L_0$ | [Tail](../Nematic/BoundTail.lean) | 9 | 858 | 4 | 4 | `127629600000000` | `38000000` | $-0.531790$ |
| $L_0$ | [Square](../Nematic/BoundSquare.lean) | 9 | 433 | 8 | 16 | `30361920000000` | `26000000` | $-0.031627$ |
| $L_0$ | [Fork](../Nematic/BoundFork.lean) | 9 | 454 | 8 | 8 | `93111840000000` | `46000000` | $-0.193983$ |
| $L_1$ | [Rect](../Nematic/BoundRect.lean) | 6 | 29 | 8 | 8 | `213280800000000` | `60000000` | $-0.444335$ |
| $L_1$ | [Star](../Nematic/BoundStar.lean) | 6 | 46 | 4 | 4 | `105327600000000` | `60000000` | $-0.438865$ |

`first_value` and `second_value` in [Collect](../Nematic/Collect.lean) verify
that the allocated patch coefficients sum exactly to `mainRow` and `changeRow`
using base $2^{64}$ radix arithmetic and $\ell^1$ bounds, yielding
$L_0 \ge -0.757400$ and $L_1 \ge -0.883200$.

### Reduction from the full Hilbert space to small integer blocks

[Angular](../Nematic/Angular.lean) constructs an explicit unitary change of
basis from Cartesian colors to magnetic eigenstates with rational real and
imaginary entries ($1$ and $(1 \pm i)/2$). In this basis, $T$ swaps colors and
$P$ maps any pair summing to $2$ equally to all such pairs.
[Ladder](../Nematic/Ladder.lean) and [ScalarOp](../Nematic/ScalarOp.lean) prove
commutation with total spin ladder operators, and `zero_level` in
[ZeroLevel](../Nematic/ZeroLevel.lean) shows that every eigenvalue admits a
nonzero eigenvector of total magnetization zero (without assuming which spin
multiplet attains the ground eigenvalue).

[Motion](../Nematic/Motion.lean) and [TileSigns](../Nematic/TileSigns.lean)
decompose the zero-magnetization subspace into simultaneous eigenspaces of
commuting spatial reflections and spin reversal. Each `Cover*` module checks
over all $3^n$ ternary configurations that every zero-magnetization state is
covered by an orbit representative; any representative stabilized by a symmetry
carrying parity $-1$ is forced to have zero amplitude
([OrbitCover](../Nematic/OrbitCover.lean)).

[Tile](../Nematic/Tile.lean) reconstructs all 81 rows of each four-site word
action, which [TileLift](../Nematic/TileLift.lean) and [Deck](../Nematic/Deck.lean)
lift to the full patch. [ScoreRows](../Nematic/ScoreRows.lean) checks row
reconstruction across all orbit representatives, packing signed action entries
into 56-bit lanes offset by $2^{55}$ ([RectCode](../Nematic/RectCode.lean),
[OrbitPacking](../Nematic/OrbitPacking.lean)). The 6-site patches `Rect` and
`Star` check `validPart` directly, while the 9-site patches `Tail`, `Square`,
and `Fork` use [FastRows](../Nematic/FastRows.lean) to evaluate all parity
transforms simultaneously via signed bit shifts and additions and prove
equivalence with the full row condition via `certify`.

In [ParityAction](../Nematic/ParityAction.lean), `equation` relates any
shifted-operator eigenvalue $\lambda$ with sampled orbit amplitudes $v_i$ and
integer orbit weights $1 \le a_i \le 8$ to the real symmetric matrix $C$:

$$
\sum_j C_{ij} v_j = a_i \lambda v_i.
$$

Positive semidefiniteness of $C$ applied to the real and imaginary parts of $v$
forces $\lambda \ge 0$, and `Certified.operator_positive` in
[ParityPositive](../Nematic/ParityPositive.lean) concludes positive
semidefiniteness of the original full-space quantum operator without any
floating-point square roots for orbit normalization.

### Packed signed-radix Gram certification

In [GramKernel](../Nematic/GramKernel.lean), each row `Payload` stores the
packed action row `raw`, the integer Gram vector `lower`, the positive orbit
weight `weight` ($a_i$), and the stabilizer cancellation flag `cancel`. Rows or
columns forced to zero by a parity stabilizer have unshifted entries set to $0$,
while the shift $\sigma$ is added to every diagonal entry:

$$
C_{ij} = a_i (A_{ij} + \sigma \delta_{ij}).
$$

With $G_{ij} = v_i \cdot v_j$, [GramBounds](../Nematic/GramBounds.lean) checks

$$
C_{ij} = C_{ji},
\qquad
\bigl|C_{ij} - G_{ij} - m\tau\,\delta_{ij}\bigr| \le \tau
$$

across all $0 \le j \le i < m$ by tiling the lower triangle into regions of at
most 48 rows per side ([GramRegions](../Nematic/GramRegions.lean)), covering
$\sum h\, m(m + 1)/2 = 3{,}059{,}816$ lower-triangular pairs (and checking
symmetry of all $6{,}108{,}688$ entries) across 32 parity pages.

Each coordinate of $v_i$ is stored offset by $2^{26}$ in a 27-bit field;
`feature` in [GramCoeff](../Nematic/GramCoeff.lean) reads complete 64-entry
blocks through the diagonal block (up to 16 blocks, i.e., 1,024 entries), with
no assumption that the stored vector is lower triangular beyond the kernel
check. [GramReverse](../Nematic/GramReverse.lean),
[GramRadix](../Nematic/GramRadix.lean), and
[GramRecovery](../Nematic/GramRecovery.lean) verify that reversing one 64-lane
block in radix $2^{64}$ extracts $G_{ij} + 2^{63}$ from the degree-63 limb of a
single large-integer product without borrow or carry interference (since every
limb contribution has magnitude at most $16 \cdot 64 \cdot (2^{26})^2 = 2^{62}$).
Finally, [GramPositive](../Nematic/GramPositive.lean) proves that for every
real vector $x \in \mathbb R^m$,

$$
x^{\mathsf T} C x
  \ge \left\|\sum_i x_i v_i\right\|^2 +
      m\tau \sum_i x_i^2 -
      \frac{\tau}{2} \sum_{i, j} (x_i^2 + x_j^2)
  \ge 0,
$$

where the last two terms cancel identically. No Cholesky precision or numerical
eigenvalue sign is ever assumed.

## 4. Exact coupling-interval interpolation

Set $s = 21/1000 - \eta$ and define the exact rational constants

$$
c_0 = \frac{757802293421301}{10^{15}},
\qquad
c_1 = \frac{13121619669521}{15000000000000}.
$$

Combining the two stationarity equations (`simplify_rows`) with the two-site
coefficients, `interpolate` in [Interval](../Nematic/Interval.lean) establishes
the exact algebraic identity

$$
S(W) - B = c_0 + L_0 + s (c_1 + L_1) +
           \frac{761}{1000}\, D_\eta +
           \frac{117}{125}\, s D_0.
$$

Here $D_0 = 5c - 0.7594835284$. If $D_0 < 0$, then
$d \le c < 0.7594835284 / 5$, so $3d - 0.1754673210 \le 3/10$; together with
$D_\eta \ge 0$, this yields $D_0 \ge -(3/10)\eta$ in all cases. Since
$s \in [0, 21/1000]$, we have $c_1 - 0.8832 \ge -0.0085$ and
$(117/125) s (3/10) \le 0.0085$, whence

$$
S(W) - B \ge c_0 - 0.7574 - 0.0085 (s + \eta)
         = 0.000223793421301
         \ge \frac{1}{5000}.
$$

Multiplying by $20$ yields $b_{\mathrm{tensor}}(\omega) \ge 1/250$ uniformly on
$-1/2 \le J/K \le -979/2000$ without discrete-point interpolation.

*Scaling remark.* Using the same dense 56-bit parity-page encoding directly on a
12-site window would encounter a zero-magnetization dimension of
$[z^{12}]\,(1 + z + z^2)^{12} = \sum_{k=0}^6 \binom{12}{2k}\binom{2k}{k} = 73{,}789$
(at least $9{,}224$ representatives under eight commuting parities, requiring
over $4.7\ \mathrm{GB}$ for the action rows alone before storing Gram factors),
exceeding Palomar's 500 MiB repository limit. Whether an alternative sparse or
analytic decomposition can extend the formalization to larger $J/K$ within the
repository budget remains open.

## 5. Optional candidate regeneration

The standalone helper script [scripts/pages.py](../scripts/pages.py) reads only
the committed `Patch*.lean` and `Table*.lean` files in this repository,
reconstructs the zero-magnetization integer action matrices, rounds Cholesky
factors of $C - m\tau I$, and checks residuals. Run with no arguments, it
compares all 5 `Atlas*.lean` files and all 32 `Data*Page*.lean` files in memory
byte-for-byte against the committed Lean sources; given a new output directory
path, it writes regenerated files there instead. Exact byte reproduction can
depend on the local BLAS library, and `scripts/pages.py` supplies no premises to
the formal proof:

```sh
export OMP_NUM_THREADS=1 OPENBLAS_NUM_THREADS=1 MKL_NUM_THREADS=1
export VECLIB_MAXIMUM_THREADS=1 BLIS_NUM_THREADS=1 NUMEXPR_NUM_THREADS=1 PYTHONHASHSEED=0
python3 -B scripts/pages.py
```

All formal acceptance checks run directly on the committed Lean files via
`scripts/verify.sh` and `scripts/compare.sh` (see
[docs/Verification.md](Verification.md)).
