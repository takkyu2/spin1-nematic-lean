# Proof Guide: Quantum Nematic Order in the Spin-One Bilinear–Biquadratic Model

[Overview](../README.md) · [Independent specification](../Challenge.lean) ·
[Proofs](../Solution.lean) · [Finite certificates](Certificates.md) ·
[Module index](Modules.md) · [Verification](Verification.md)

This guide outlines the complete mathematical argument proved in Lean 4 and maps
each step to its corresponding Lean modules under `Nematic/`. Background
references and scope boundaries are summarized in the [overview](../README.md).

## 1. Where each hypothesis enters

| Proof stage | Couplings | States and geometry |
| --- | --- | --- |
| Model identities, existence, and pressure limit | All $J, K \in \mathbb R$ | Arbitrary finite graphs, countable vertex sets, and $\mathbb Z^2$ |
| Dipole vanishing and uniaxial remote selection | $K > 0$, $-1 < J/K < 0$ | Connected infinite graphs with local finite approximations, and all translation-invariant energy-density minimizers on $\mathbb Z^2$ |
| Translation invariance and density minimization of periodic limits | $K > 0$, $-1 < J/K < 0$ | Even periodic squares, with no assumption on finite-volume ground-space degeneracy |
| Convergence of the tensor Bragg weight | Independent of couplings | Arbitrary translation-invariant states on $\mathbb Z^2$ |
| Uniform quadrupolar lower bound $b_{\mathrm{tensor}} \ge 1/250$ | $K > 0$, $-1/2 \le J/K \le -979/2000$ | All translation-invariant energy-density minimizers on $\mathbb Z^2$ (hence all even periodic ground-state limits) |

**Order of limits.** In every finite-box limit, the zero-temperature variational
problem is solved exactly in each finite volume first. A single subsequence is
then chosen that converges simultaneously on every local word as the volume
grows. Only after fixing the infinite-volume state do we take large-window
averages or send distant sites to infinity. In the branch that assumes
`Minimizes` directly, convergence from finite-volume ground states is never
assumed; finite boxes enter only as variational competitors or local probes.

## 2. From finite boxes to the thermodynamic limit

### State space and Hamiltonian

In [Model](../Nematic/Model.lean), the many-body basis on a finite vertex set
$X$ consists of color configurations $\sigma : X \to \{0, 1, 2\}$. The
single-site matrix unit $E_{ab}(x)$ maps local color $b$ to $a$ at site $x$
while leaving all other sites unchanged, and a `Word` records an ordered list
of site-indexed matrix units (preserving product order even when sites repeat).
The lemma `matrix_expansion` in [Local](../Nematic/Local.lean) expands every
finite-volume matrix $D$ as

$$
D = \sum_{\sigma, \tau} D_{\sigma\tau}
    \prod_{x \in X} E_{\sigma(x), \tau(x)}(x),
$$

so arbitrary two-sided local matrix tests reduce to finite linear combinations
of words. Using `ensemble_family`, every element of the closed convex hull
`ensembles X` is represented by a finite family of vectors whose weights are
absorbed into the vector norms; the unnormalized structure `Rep` supports
conditioning and measurement steps before renormalization.

In [Algebra](../Nematic/Algebra.lean), direct calculation gives
$S^a S^b = \delta_{ab} I - E_{ba}$. Introducing the two-site swap $T$ and the
singlet-like projector $P = \sum_{a,b} E_{ab} \otimes E_{ab}$ (normalized so
that $T P = P T = P$, $T^2 = I$, and $P^2 = 3P$), we obtain the exact bond
identities

$$
\mathbf S_i \cdot \mathbf S_j = T - P,
\qquad
(\mathbf S_i \cdot \mathbf S_j)^2 = I + P,
\qquad
-H_{ij} = K I - J T + (K + J) P.
$$

The theorem `score_eq` identifies the variational functional `score` with
$-\mathrm{Re}\,\langle \psi, H \psi \rangle$ (with no additive shift).
[Ground](../Nematic/Ground.lean) establishes attainment of the maximum score by
a normalized vector and proves left and right annihilation by $H - E_0$ in any
mixed ground state.

### Local approximations, pressure, and translation invariance

Every word expectation lies in the closed unit disk, so Tychonoff compactness
extracts locally convergent subsequences whenever the vertex set is countable.
Eventual injectivity of the labeling map `(B n).p` on each fixed finite set
ensures that every finite restriction of the limit belongs to `ensembles`. In
[Exhaust](../Nematic/Exhaust.lean), connectivity and a uniform degree bound
imply countability of the vertex set, and increasing induced finite subgraphs
realize `Approximates` and `Limit` simultaneously.

In [Torus](../Nematic/Torus.lean), the periodic square torus of side length
$m = L + 3$ is endowed with one horizontal and one vertical positive-direction
bond per site, giving a simple graph with $2m^2$ edges and degree bound $4$.
Translation-averaging finite ground states produces translation-invariant
limits. In [Thermodynamics](../Nematic/Thermodynamics.lean),
`Ground.comparison` restricts any translation-invariant competitor to an
$m \times m$ square and estimates the boundary loss from periodic wrap-around;
if each bond gain is bounded in modulus by $B$, the per-site discrepancy is at
most $4B / m$. This yields attainment of the minimum energy density and
convergence of the maximum torus gain density `boxPressure`.

To upgrade arbitrary (non-averaged) even periodic ground-state limits to
translation-invariant minimizers when $-J > 0$ and $K + J > 0$,
[Perron](../Nematic/Perron.lean) uses the positivity of all off-diagonal bond
weights: for any ground vector $\psi$, the entrywise modulus $|\psi|$ is also a
ground vector, and zeros propagate along every bond swap. Because bond swaps
generate every lattice translation on the torus, summing $|\psi|$ over all
translations yields a translation-invariant ground vector $v$ with
$v_\sigma \ne 0$ whenever $\psi_\sigma \ne 0$. The ground vector
$v_\sigma \psi - \psi_\sigma v$ vanishes at $\sigma$, hence vanishes along its
entire translation orbit, forcing $\psi$ itself (and therefore every mixed
ground state) to be translation-invariant without assuming ground-state
uniqueness.

### Tensor Bragg intensity

[Kernel](../Nematic/Kernel.lean) establishes positive semidefiniteness of the
nine-component contracted quadrupole correlation kernel. Writing $C(F, G)$ for
the real inner product of the window averages on nonempty finite subsets $F, G$
and $I(F) = C(F, F)$, the lemmas `avg_polar` and `avg_mixed_limit` in
[Bragg](../Nematic/Bragg.lean) show that for any fixed nonempty $F \subset \mathbb Z^2$,

$$
2\,\mathrm{avg}_{z \in B_m} C(B_m, z + F) \le I(B_m) + I(F),
\qquad
\mathrm{avg}_{z \in B_m} C(B_m, z + F) - I(B_m) \longrightarrow 0
$$

as $m \to \infty$, where the discrepancy arises solely from the boundary of
$B_m$ under finitely many shifts. Consequently $\limsup_{m \to \infty} I(B_m) \le I(F)$
for every nonempty $F$. Combining this with the infimum definition of `bragg ω`
proves `bragg_limit` along all integer side lengths $m = L + 3 \ge 3$ (not
restricted to even lengths).

## 3. Selection on general connected graphs (`-1 < J/K < 0`)

### Positivity of parity-preserving local transitions

Throughout this section, $e_n \ge 0$ denotes an upper bound on the **total**
ground-energy excess over the entire finite graph (with $e_n = 0$ for exact
ground states, and $e_n \to 0$ for the conditioned sequences `Near`). In
[Panel](../Nematic/Panel.lean), let $\rho$ be the finite-volume density matrix
in the color basis with diagonal probabilities $p_\sigma = \rho_{\sigma\sigma}$,
and let $T$ denote an elementary configuration permutation generated by
nearest-neighbor color swaps and equal-color pair updates.

In [Comparison](../Nematic/Comparison.lean), we define the geometric weight and
phase discrepancy

$$
a_{\sigma\tau} = \sqrt{p_\sigma p_\tau},
\qquad
b_{\sigma\tau} = 1 - \frac{\mathrm{Re}\,\rho_{\sigma\tau}}{a_{\sigma\tau}}
$$

(with $b_{\sigma\tau} = 1$ when $a_{\sigma\tau} = 0$, where $\rho_{\sigma\tau} = 0$).
These satisfy $0 \le b_{\sigma\tau} \le 2$, $a_{\sigma\tau} b_{\sigma\tau} = a_{\sigma\tau} - \mathrm{Re}\,\rho_{\sigma\tau}$,
and the approximate triangle inequality $b_{\sigma\upsilon} \le 2(b_{\sigma\tau} + b_{\tau\upsilon})$.
Because $-J > 0$ and $K + J > 0$, replacing the state by the nonnegative pure
state with amplitudes $\sqrt{p_\sigma}$ cannot decrease `score`, which bounds
the $a_{\sigma, T\sigma}$-weighted phase discrepancy by the total energy excess.

To control configurations where $a_{\sigma, T\sigma}$ is small,
[Cost](../Nematic/Cost.lean) compares against the trial state with amplitudes
$\sqrt{(1 - \epsilon) p + \epsilon (p \circ T)}$, whose energy loss depends
only on the bonds incident to the modified edge. In [Walk](../Nematic/Walk.lean),
`Control.transfer` yields, for any test $0 \le k_\sigma \le 2$ and
$0 < \delta \le 1/2$,

$$
\frac{\delta}{2} \sum_\sigma p_\sigma k_\sigma
  \le \sum_\sigma a_{\sigma, T\sigma} k_\sigma + 4e + (4c + 2)\delta^2,
$$

where $e$ is the energy excess divided by the positive transition rate and $c$
depends only on the transition rates and the local degree bound. Sending the
volume to infinity before sending $\delta \downarrow 0$ yields the `Walk`
property (closure of zero-mean nonnegative tests under $T$, together with
vanishing $p$-mean phase discrepancy), which composes over finite sequences and
case splits via `Walk.trans` and `Walk.cover`.

In [Paths](../Nematic/Paths.lean) and [Signs](../Nematic/Signs.lean), sequences
of swaps and pair updates along paths in the connected graph realize two-site
equal-color transitions and three-site cyclic transitions. Because the
Hamiltonian is invariant under common real orthogonal rotations of the Cartesian
basis ([Rotation](../Nematic/Rotation.lean)), the same estimates hold in every
such rotated basis. [Slab](../Nematic/Slab.lean) (`Near.signed`) concludes that
for all distinct sites and every common real orthogonal basis,

$$
\mathrm{Re}\,\omega\bigl(E_{ab}(x) E_{ab}(y)\bigr) \ge 0,
\qquad
\mathrm{Re}\,\omega\bigl(E_{ab}(x) E_{bc}(y) E_{ca}(z)\bigr) \ge 0.
$$

### Remote conditioning and extreme-point factorization

Let $U \le \mathrm{cofinite}$ be a free ultrafilter on $V$. In
[Remote](../Nematic/Remote.lean), $M(w, l) = \mathrm{remote}\, U\, \omega\, w\, l$
is defined recursively by $M(w, []) = \omega(w)$ and

$$
M(w, i :: l) = \lim_{x \to U} M\bigl(w E_i(x),\, l\bigr),
$$

so the limit over the tail $l$ is taken before the limit over the head $i$.
Boundedness of all word expectations ensures existence at every step, and
because distant sites eventually avoid the support of any fixed local word,
inserting a matrix unit inside a local word gives the same limit as placing it
at the end (`Local.remote_central`), for arbitrary remaining remote lists $l$.

In [Reach](../Nematic/Reach.lean), `low` denotes the set of local limits of
`Near` sequences. For any one-site Hermitian involution $A$ ($A^\dagger = A$,
$A^2 = I$), real scalars $c, d \in \mathbb R$, and nonempty finite set $F$ of
distant sites, we apply the operator

$$
B_F = c I + \frac{d}{|F|} \sum_{x \in F} A(x).
$$

Using the cancellation of disjoint perturbations in
[Cancellation](../Nematic/Cancellation.lean), [TestCost](../Nematic/TestCost.lean)
bounds the unnormalized energy excess of the filtered state by

$$
2 c^2 e + 2 d^2 \left[\sqrt{e (e + 2C)} + \frac{(2D + 1)(e + C)}{|F|}\right],
$$

where $D$ is the uniform degree bound and $C = 2 D B$ bounds the energy change
of modifying a single site. Fixing finitely many local words,
[Sampling](../Nematic/Sampling.lean) and [TestEval](../Nematic/TestEval.lean)
approximate the single and double ultrafilter limits by uniform averages over
finite subsets $F$ (with diagonal fraction $1 / |F|$), and sending the volume
and $|F|$ to infinity shows in [Condition](../Nematic/Condition.lean)
(`low_stable`) that the resulting rescaled state stays in the closed cone
generated by `low`.

Let $T_A$ be the linear operator in [Push](../Nematic/Push.lean) appending $A$
to the remote index list, and let $\mathcal S$ be the closed convex hull of the
remote moment tables generated by `low`. The stability above means that
$(c + d T_A)^2$ preserves the closed cone of $\mathcal S$. Taking $|d|$ small
enough that powers of $T = d T_A$ vanish coordinatewise,
[Splitting](../Nematic/Splitting.lean) places $(I - T^2) M$—and hence, together
with $(I \pm T)^2 M$, both $(I \pm T) M$—inside the closed cone. By
`split_extreme` in [Rays](../Nematic/Rays.lean), every extreme point $M$
satisfies $T_A M = (T_A M)(\varnothing, \varnothing)\, M$. Extending from
Hermitian involutions to all single-site matrix units in
[Factor](../Nematic/Factor.lean) yields the exact factorization

$$
M(w, l) = M(w, \varnothing) \prod_{i \in l} R_i,
\qquad
R_i = M(\varnothing, [i]).
$$

### Uniaxial matrices, weak cluster points, and joint approximate spectrum

In [Orientation](../Nematic/Orientation.lean), we diagonalize the real part of
the Hermitian matrix $R$ by a real orthogonal transformation. In that basis,
off-diagonal entries are purely imaginary, whereas the two-site sign inequality
gives $\mathrm{Re}(R_{ab}^2) \ge 0$, forcing $R$ to be real diagonal with
nonnegative entries summing to $1$. Applying the three-site cyclic sign
inequality under real orthogonal rotations, `CyclePositive.mix` in
[Tilt](../Nematic/Tilt.lean) proves that whenever two eigenvalues satisfy
$v_p \ne v_r$, the third eigenvalue obeys $v_q \le (1 - t) v_p + t v_r$ for all
$0 < t < 1$; letting $t \downarrow 0$ forces the lower two eigenvalues to be
equal. Thus every extreme $R$ has the uniaxial form
$R = (1 - p) I_3 / 3 + p\, n n^{\mathsf T}$ with $0 \le p \le 1$ and
$\|n\| = 1$ (including the isotropic case $p = 0$).

[Axis](../Nematic/Axis.lean) applies the Krein–Milman theorem to recover the
closed convex hull representation `Uniaxial` for every remote table. Since every
uniaxial matrix is real symmetric, every antisymmetric spin insertion vanishes
on the closed convex hull, and [Dipole](../Nematic/Dipole.lean) upgrades
ultrafilter convergence along all $U \le \mathrm{cofinite}$ to full `cofinite`
convergence (`NoDipole`). [Claims](../Nematic/Claims.lean) then establishes the
existence of two-sided weak cluster points, associates a common ultrafilter $U$
to each cluster point, and shows that any scalar cluster point is itself
uniaxial.

For the joint approximate spectrum, given a finite embedding $f : X \hookrightarrow V$
and a finite-volume matrix $D$, `tested` expands $D^\dagger D$ in the local word
slot to produce a moment array $z : \mathrm{List}\,\mathrm{Ind} \to \mathbb C$
normalized by $z([]) = 1$, with nine-component residual

$$
\sum_{i \in \mathrm{Ind}} \mathrm{Re}\bigl(
  z([i^*, i]) - \overline{r_i}\, z([i]) - r_i\, z([i^*]) + |r_i|^2 z([])
\bigr),
$$

where $(a, b)^* = (b, a)$. In [Values](../Nematic/Values.lean), this residual
evaluates on any uniaxial generator to $z([]) \sum_i |R_i - r_i|^2$; compactness
of the uniaxial family gives a uniform positive gap for any $r$ outside it,
which passes to the closed convex hull and restricts every `ApproxValue` to the
uniaxial family. To prove existence of at least one `ApproxValue`,
[LocalProbe](../Nematic/LocalProbe.lean) establishes compactness of the closed
convex hull of normalized local tests $z$, and
[ProbeSite](../Nematic/ProbeSite.lean) inserts a fresh-site projection
$(I + A)/2$ outside the support of $f$ and sends it to infinity along $U$ so
that extreme points factorize quadratic remote moments. In
[SpectrumExists](../Nematic/SpectrumExists.lean), `zero_error` shows that the
residual vanishes at $r_i = z([i])$ on an extreme point; continuity and linearity
of the residual then produce normalized local vectors with arbitrarily small
residual.

## 4. Selection for all translation-invariant density minimizers

Applying the finite-graph argument directly to a general `Minimizes` state fails
because the boundary excess of a large box scales with the perimeter rather than
vanishing. Instead, we place many disjoint copies of a single local improvement
at positive density. In [Penalty](../Nematic/Penalty.lean), `uniform_penalty`
shows that if a fixed parity-preserving test has real expectation strictly below
$-\delta$, then there exists a fixed finite region and a local modification
achieving a score gain of at least $k > 0$ (otherwise an expanding sequence of
local regions would contradict the finite-graph sign theorem of Section 3).

[Packing](../Nematic/Packing.lean), [Batch](../Nematic/Batch.lean), and
[BatchScore](../Nematic/BatchScore.lean) place disjoint translates of this
region at positive density on even periodic tori and sum the simultaneous local
gains against the torus ground-state score. In [Deficit](../Nematic/Deficit.lean),
`packed_penalty` bounds arbitrary subset sums of the test values against the
per-cell energy deficit, which vanishes in the thermodynamic limit by density
minimization and the pressure limit.

For remote conditioning, [Selector](../Nematic/Selector.lean) introduces
additive positive maps $T$ dominated by the identity ($0 \le T \le \mathrm{id}$)
and defines `selected ω` as the normalized states arising from $T\omega$. The
lemma `select_finset` turns the subset inequality into a bound allowing a
distinct map $T$ at each translate without assuming translation invariance of
the conditioned state ([Translation](../Nematic/Translation.lean)).
[Positive](../Nematic/Positive.lean) and [Selected](../Nematic/Selected.lean)
realize remote projection conditioning via such positive maps and carry through
extreme-point factorization on `selected ω`, yielding `density_selection` in
[Density](../Nematic/Density.lean) without needing any converse to `periodic`.

## 5. Infrared bound for the quadrupole tensor

### Bond-centered reflection positivity and weak local measurements

We now assume $K + 2J \ge 0$ and $-J \ge 0$. Bisecting an even periodic torus
across bond midpoints, [CompletionC](../Nematic/CompletionC.lean) and
[CrossBound](../Nematic/CrossBound.lean) construct the two reflected
purifications of a bipartite complex state vector and estimate the crossing
terms. [MirrorCost](../Nematic/MirrorCost.lean) controls squared differences of
real one-site expectations across the cut by the bond gain, and
[ReflectTotal](../Nematic/ReflectTotal.lean) performs a two-stage minimization
over the unit sphere (minimizing first the shifted functional, then the
unshifted functional on its minimizers) to combine all reflection planes into a
single global bound.

In [Gaussian](../Nematic/Gaussian.lean), `gaussian` states that for any
unnormalized finite-volume state $m$, real single-site matrix $A$, and real
auxiliary field $v_x$ on an even torus with $V_L$ sites and maximum gain density
$P_L$,

$$
\mathrm{score}(m) +
  K \sum_{e = (x, y)} \left[
      \Delta_e v\,\mathrm{Re}\,m(A_x - A_y) -
      \frac{1}{2} (\Delta_e v)^2 \|A\|_{\mathrm F}^2\, m(I)
    \right]
  \le P_L V_L\, m(I),
$$

where $\Delta_e v = v_x - v_y$. The auxiliary field $v$ is purely a variational
probe; all public theorems remain strictly zero-field.

[Instrument](../Nematic/Instrument.lean), [Quiet](../Nematic/Quiet.lean), and
[Measure](../Nematic/Measure.lean) define two-outcome quantum instruments
($K_+^\dagger K_+ + K_-^\dagger K_- = I$) equipped with outcome-dependent
auxiliary fields and sum the Gaussian inequality over both outcomes without
assuming statistical independence. Packing disjoint local instruments at
positive density ([Placement](../Nematic/Placement.lean), `Minimizes.measure`)
eliminates the boundary error per copy in the thermodynamic limit, showing that
the summed post-measurement shifted gain cannot exceed the pre-measurement gain
in any translation-invariant density minimizer.

In [Weak](../Nematic/Weak.lean), setting $Q = t F$ we form the exactly
normalized rational Kraus operators

$$
U = (I - Q^\dagger Q)(I + Q^\dagger Q)^{-1},
\qquad
V = 2 Q (I + Q^\dagger Q)^{-1},
\qquad
K_\pm = \frac{1 + i}{2}(U \pm V),
$$

with outcome-dependent fields $\pm 2 t v$. Taking the thermodynamic limit first
and then extracting the quadratic $t^2$ coefficient as $t \to 0$
([Source](../Nematic/Source.lean), [Perturb](../Nematic/Perturb.lean),
[FirstMoment](../Nematic/FirstMoment.lean)) yields `Minimizes.first_moment`:
for $B = \sum_e \Delta_e v (A_x - A_y)$,

$$
K \left[
  \mathrm{Re}\,\omega(F^\dagger B + B F) -
  \frac{1}{2} \|A\|_{\mathrm F}^2 \sum_e (\Delta_e v)^2
\right]
\le
\mathrm{Re}\,\omega\!\left(
  F^\dagger H F - \frac{1}{2}(F^\dagger F H + H F^\dagger F)
\right),
$$

where $H$ contains only the finite set of bonds touching the support of $F$,
requiring no infinite-volume Hamiltonian eigenstate assumption.

### Nine-component contraction and Fourier representation

Dividing by $K > 0$, set $j = J/K$ and $\eta = 1 + 2j$.
[PointGroup](../Nematic/PointGroup.lean) and [Mirror](../Nematic/Mirror.lean)
symmetrize any density minimizer under the square-lattice point group while
preserving `bragg`, yielding directional isotropy of the nearest-neighbor
correlations without assuming spin-rotation invariance.

In [Frame](../Nematic/Frame.lean) and [Correlation](../Nematic/Correlation.lean),
the normalized tensor correlation $q(x)$ and auxiliary correlation $d(x)$ satisfy,
for $x \ne 0$ (where $T_{0, x}$ and $P_{0, x}$ act on the two sites $0$ and $x$),

$$
q(x) = \frac{1}{20} \sum_{a, b} \mathrm{Re}\,\omega(Q_0^{ab} Q_x^{ab})
     = \frac{\omega(T_{0, x} + P_{0, x})}{10} - \frac{1}{15},
\qquad
d(x) = \frac{\omega(P_{0, x} - T_{0, x})}{6},
$$

with $q(0) = 1/3$. Writing $c = q(e_1)$ and $d = d(e_1)$, the normalized
single-bond gain is $\frac{4}{3} + 5c + 3\eta d$.

Substituting $F = \sum_x f_x Q_x^{ab}$ and $A = Q^{ab}$ into the first-moment
inequality and summing over all nine pairs $(a, b)$,
[Kick](../Nematic/Kick.lean), [Excitation](../Nematic/Excitation.lean), and
[BondMoment](../Nematic/BondMoment.lean) localize the double commutator onto
bonds and split it into difference and sum channels with coefficients

$$
u = -j(c - d),
\qquad
w = (1 + j)(c + d).
$$

[TensorBound](../Nematic/TensorBound.lean) and
[KernelBound](../Nematic/KernelBound.lean) (`Minimizes.kernel_bound`) obtain,
for all finitely supported real functions $v, f$,

$$
4 \sum_{x, y} v_x f_y\, (\Delta q)(x - y)
\le
\sum_{\langle x, y \rangle} (v_x - v_y)^2 +
3 \sum_{\langle x, y \rangle} \bigl[u (f_x - f_y)^2 + w (f_x + f_y)^2\bigr],
$$

using the nonnegative lattice Laplacian
$(\Delta q)(x) = \sum_{a=1}^2 \bigl(2 q(x) - q(x + e_a) - q(x - e_a)\bigr)$.

In [Zone](../Nematic/Zone.lean), momentum space is the product of two unit
circles (with zero momentum at the identity $1$) and
$\gamma(k) = (\cos k_1 + \cos k_2)/2$. [Functional](../Nematic/Functional.lean)
and [Grid](../Nematic/Grid.lean) construct the uniform Brillouin-zone average
$\mathcal I$ as a weak limit of finite-grid averages, while
[Fejer](../Nematic/Fejer.lean) and [Overlap](../Nematic/Overlap.lean) construct
positive linear functionals $S$ and $M$ having $q$ and $\Delta q$ as their
cosine moments. Testing with window-truncated sine and cosine waves in
[Plane](../Nematic/Plane.lean) and sending the window size to infinity in
[Infrared](../Nematic/Infrared.lean) and [Tangent](../Nematic/Tangent.lean)
proves $u, w \ge 0$ (hence $c \ge d$ when $-j > 0$) and, for every nonnegative
continuous function $f$,

$$
M(f) \le \mathcal I\!\left(f \sqrt{\frac{3}{4} D\, D_{u,w}}\right),
$$

where $D(k) = 4(1 - \gamma)$ and $D_{u,w}(k) = 4\bigl[u(1 - \gamma) + w(1 + \gamma)\bigr]$.

### Isolating the zero-momentum weight

In [Harmonic](../Nematic/Harmonic.lean), setting $s = (1 + \gamma)/2$ and
$H_n = \frac{1}{8} \sum_{k=0}^{n-1} s^k$ gives $D H_n = 1 - s^n$, so for every
trigonometric polynomial $W$,

$$
M(H_n W) = S(W) - S(s^n W).
$$

In [Detection](../Nematic/Detection.lean), each nonempty finite window $F$ has
Fejér kernel $A_F(k) = \bigl||F|^{-1} \sum_{x \in F} e^{i k \cdot x}\bigr|^2$,
which satisfies $S(A_F) = I(F) / 20$ and $A_F(1) = 1$. Whenever $W(1) \le 1$,
for any $\varepsilon > 0$ choosing $n$ sufficiently large ensures
$s^n (W - A_F) < \varepsilon$ everywhere on the Brillouin zone. Thus any
$n$-independent upper bound $M(H_n W) \le B$ implies
$20\bigl[S(W) - B\bigr] \le b_{\mathrm{tensor}}$, avoiding any pointwise
evaluation of singular integrands at zero momentum.

[Budget](../Nematic/Budget.lean) and [FilterBound](../Nematic/FilterBound.lean)
establish the explicit uniform budget

$$
B = 0.05102726 + 0.0284435\, u + 0.4655827\, w,
$$

where every decimal stands for an exact rational number. The remaining finite
inequalities—the width-3 variational strip bound in
[Witness](../Nematic/Witness.lean), the five certified integer Gram patches
collected in [Collect](../Nematic/Collect.lean), and the closed-interval
interpolation in [Interval](../Nematic/Interval.lean)—are detailed in
[docs/Certificates.md](Certificates.md).

## 6. Simultaneous coexistence in the same state

In [Order](../Nematic/Order.lean), `Tile.Patches.tensor_minimum` applies
point-group symmetrization and coupling rescaling by $K > 0$ to prove
$b_{\mathrm{tensor}}(\omega) \ge 20 / 5000 = 1/250$ for every
translation-invariant energy-density minimizer $\omega$ throughout
$-1/2 \le J/K \le -979/2000$. Finally, `quantum_nematic` in
[Solution.lean](../Solution.lean#L57) applies `periodic` when $\omega$ arises as
an even periodic ground-state limit (and uses `Minimizes` directly otherwise),
then applies `tensor_minimum`, `bragg_limit`, and `density_selection` to this
**same** state $\omega$ without re-extracting any subsequence or altering the
state.
