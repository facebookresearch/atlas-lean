# Existence, uniqueness and endpoint atoms of the boundary-coupled weak solution

Let $F, G \colon [0, 1] \to \mathbb{R}$ be infinitely differentiable functions such that $F$ has simple zeros at $0$ and at $1$, $F(x) > 0$ for $0 < x < 1$, and $G(0) = G(1) = 0$, and let $\Psi$ be the infinitely differentiable positive function on $[0, 1]$ with $F(x) = x(1 - x)\Psi(x)$, as on [Boundary-coupled weak solution of a degenerate forward equation on the unit interval](boundary-coupled-weak-solution.md). Let $p^0$ be a [positive Radon measure](../../../../MeasureTheory/measures/regular-measures/radon-measures/regular.md) on $[0, 1]$, and write $a^0 = p^0(\{0\})$ and $b^0 = p^0(\{1\})$.

Then the forward equation $\partial_t p = \partial_x^2(Fp) - \partial_x(Gp)$ on $(0, 1)$ with $p(0, \cdot) = p^0$ has exactly one [boundary-coupled weak solution](boundary-coupled-weak-solution.md) $p$, up to equality for almost every $t$. There is a function $q \colon (0, \infty) \times [0, 1] \to \mathbb{R}$ such that the map $t \mapsto q(t, \cdot)$ from $(0, \infty)$ to $C^\infty([0, 1])$ is infinitely differentiable, $q$ is a classical solution of $\partial_t q = \partial_x^2(Fq) - \partial_x(Gq)$ on $(0, \infty) \times (0, 1)$, and, for almost every $t > 0$,

$$p(t)(\{0\}) = a(t), \qquad p(t)(\{1\}) = b(t), \qquad p(t)(B) = \int_B q(t, x) \, dx \ \text{ for every Borel set } B \subseteq (0, 1),$$

where $dx$ is [Lebesgue measure](../../../../MeasureTheory/lebesgue-measure/lebesgue-measure-on-euclidean-spaces/lebesgue-measure-on-the-real-line/lebesgue-measure.md) and

$$a(t) = a^0 + \Psi(0) \int_0^t q(s, 0) \, ds, \qquad b(t) = b^0 + \Psi(1) \int_0^t q(s, 1) \, ds.$$

## Remarks

The source's claims beyond the statement above. "We also have that $a(t)$ and $b(t)$ belong to $C([0,\infty)) \cap C^\infty(\mathbb R_+)$." and "For large time, we have that $\lim_{t\to\infty} q(t,x) = 0$, uniformly, and that $a(t)$ and $b(t)$ are monotonically increasing functions such that $a^\infty := \lim_{t\to\infty} a(t) = \int_0^1 (1 - \psi(x))\, p^0(x) \, dx$ and $b^\infty := \lim_{t\to\infty} b(t) = \int_0^1 \psi(x)\, p^0(x) \, dx$." (Chalub and Souza, Theorem 1.2, p. 491), where $\psi$ satisfies "$F(x)\psi'' + G(x)\psi' = 0$, $\psi(0) = 0$, and $\psi(1) = 1$" ((1.3), p. 490).

## Depends on

- [Boundary-coupled weak solution of a degenerate forward equation on the unit interval](boundary-coupled-weak-solution.md)
- [Regular measure](../../../../MeasureTheory/measures/regular-measures/radon-measures/regular.md)
- [Lebesgue measure on the real line](../../../../MeasureTheory/lebesgue-measure/lebesgue-measure-on-euclidean-spaces/lebesgue-measure-on-the-real-line/lebesgue-measure.md)

## Proof depends on

- [Interior regularity of boundary-coupled weak solutions](interior-regularity-of-boundary-coupled-solutions.md)

## Expansion

The source's proof (pp. 496–497) substitutes the form of $p(t)$ into the definition of a boundary-coupled weak solution, integrates by parts in $x$, and determines the masses at the endpoints by test functions that vanish at the other endpoint. Three of its steps have no page:

1. The splitting of a Radon measure on $[0, 1]$ into its parts on $\{0\}$, $(0, 1)$ and $\{1\}$, by which the source writes $p^0$ and $p(t)$ (Lemma 4.1 and the text after it, p. 495).
2. The conclusion, from $-\int_0^\infty a(t)\, \partial_t \varphi(t, 0) \, dt = \int_0^\infty q(t, 0) \Psi(0) \varphi(t, 0) \, dt$ for the test functions that vanish at $x = 1$, that $a(t) - \Psi(0) \int_0^t q(s, 0) \, ds - a^0$ is constant, "everywhere, in as much as the integral is continuous" (p. 497), and the same for $b$.
3. Integration by parts in $x$ on $[0, 1]$, with its boundary terms ("integrating by parts we obtain that", p. 496). Lead: Mathlib's `intervalIntegral.integral_mul_deriv_eq_deriv_mul_of_hasDerivAt` (`Mathlib/MeasureTheory/Integral/IntervalIntegral/IntegrationByParts.lean`), for functions continuous on the closed interval and differentiable inside it.

[Interior regularity of boundary-coupled weak solutions](interior-regularity-of-boundary-coupled-solutions.md) is itself a node to expand. A good expansion gives the three steps pages, from the source or from a text that proves them.

## Sources

- F. A. C. C. Chalub and M. O. Souza, "A non-standard evolution problem arising in population genetics", *Communications in Mathematical Sciences* 7 (2009), no. 2, 489–502, <https://doi.org/10.4310/CMS.2009.v7.n2.a11>, read in the publisher's copy: Section 1, (1.3), p. 490, and Theorem 1.2, p. 491; Section 4, Lemma 4.1, p. 495, and Theorem 4.3 and its proof, pp. 496–497.
