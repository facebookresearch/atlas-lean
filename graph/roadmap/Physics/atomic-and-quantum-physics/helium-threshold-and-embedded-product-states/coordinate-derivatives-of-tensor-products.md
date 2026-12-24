# Coordinate derivatives of tensor products of distributions

Let $U\subseteq\mathbb R^p$ and $V\subseteq\mathbb R^q$ be open, where $p,q$ are positive integers, and write $x\in U$ and $y\in V$. Let $S$ and $T$ be complex distributions on $U$ and $V$, respectively. For a distribution $W$, a coordinate $z$ and a smooth compactly supported test function $\varphi$, the derivative convention is $\langle\partial_z W,\varphi\rangle=-\langle W,\partial_z\varphi\rangle$ with bilinear pairing.

For the distributional tensor product on $U\times V$, the coordinate derivatives satisfy

$$
\partial_{x_i}(S\otimes T)=(\partial_{x_i}S)\otimes T,\qquad
\partial_{y_j}(S\otimes T)=S\otimes(\partial_{y_j}T)
\qquad(1\le i\le p,\ 1\le j\le q).
$$

Here a locally integrable function $f$ represents the distribution $\varphi\mapsto\int f\varphi$ with respect to Lebesgue measure. For $S$ and $T$ represented by locally integrable functions $f$ and $g$, their tensor product is represented by $(x,y)\mapsto f(x)g(y)$.

## Depends on

- [Complex distribution](../../../AlgebraicGeometry/constructible-sheaves-and-d-modules/subanalytic-sheaves-and-tempered-distributions/tempered-distribution-section-models/complex-distribution.md)
- [Test function on an open set](../../../Analysis/partial-differential-equations/elliptic-equations/weak-solutions-of-elliptic-equations/is-test-function-on.md): real and imaginary parts of a test.
- [Tensor product of distributions](../../../Analysis/distributions/oscillatory-integrals-and-kernels/tensor-product-of-distributions.md)
- [Action of a differential operator on distributions](../../../Analysis/distributions/distributional-derivatives/action-of-a-differential-operator-on-distributions.md)
- [Local integrability on a set](../../../MeasureTheory/integration/bochner-integration-and-integrability/local-integrability-along-a-set/integrability-near-every-point-of-a-subset.md)
- [Bochner integral](../../../MeasureTheory/integration/nonnegative-lebesgue-integral/lebesgue-integral/integral.md)

## Proof depends on

- [Tensor product of distributions](../../../Analysis/distributions/oscillatory-integrals-and-kernels/tensor-product-of-distributions.md): uniqueness on products of tests.
- [Derivative of a product in a normed algebra](../../../Analysis/calculus-in-normed-spaces/frechet-derivatives/derivative-of-a-product-in-a-normed-algebra.md): coordinate derivatives of the test functions.
- [Product integral as an iterated integral](../../../MeasureTheory/integration/product-measures-and-iterated-integrals/iterated-integrals/product-integral-as-an-iterated-integral.md): the locally integrable case.

## Sources

- Semyon Dyatlov, [*Lecture notes for 18.155: distributions, elliptic regularity, and applications to PDEs*](https://math.mit.edu/~dyatlov/18.155/155-notes.pdf#page=79), MIT, December 1, 2026, §7.1, Proposition 7.3(3), p. 79 (both coordinate identities; proof assigned in §7.4, Exercise 7.1, p. 86). For the function case see (7.1)–(7.3) and Theorem 7.1, pp. 77–79; for the pairing and derivative conventions see §2.1, Proposition 2.3 and (2.2)–(2.4), pp. 27–28, and §3.1.1, (3.2), pp. 38–39.
