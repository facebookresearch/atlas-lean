# Conditional polynomial moments on a compact state space

Fix a compact set $E\subseteq\mathbb R^d$ and a nonnegative integer $n$. Let $P_n(E)$ be the real vector space of restrictions to $E$ of polynomials of total degree at most $n$. Two polynomials that agree on $E$ represent the same element.

Let $A:P_n(E)\to P_n(E)$ be linear. Let $X$ be an adapted $E$-valued process with càdlàg paths and any initial law. Suppose that for each $p\in P_n(E)$ the process

$$
p(X_t)-p(X_0)-\int_0^t (Ap)(X_u)\,du,\qquad t\ge 0,
$$

is a martingale with respect to the filtration $(\mathcal F_t)$ of $X$ under consideration.

Then for each $p\in P_n(E)$ and each pair of deterministic times $0\le s\le t$,

$$
\mathbb E[p(X_t)\mid\mathcal F_s]=(e^{(t-s)A}p)(X_s)\qquad\text{almost surely}.
$$

The exponential acts on the finite-dimensional space $P_n(E)$. No action on polynomials of higher degree is assumed.

## Depends on

- [Compact subset](../../../Topology/compactness/compact-subsets/compact-subset.md)
- [Multivariate polynomials over a commutative semiring](../../../Algebra/polynomials/multivariate-polynomials-and-their-coefficients/polynomial-coefficient-tests/polynomials-with-an-arbitrary-variable-set.md)
- [Linear map](../../../Algebra/modules/linear-map.md)
- [Finite-dimensional vector space](../../../LinearAlgebra/bases-and-dimension/bases-and-coordinates/dimension/finite-dimensional.md)
- [Flow of a bounded linear operator](../../../Analysis/ordinary-differential-equations/one-parameter-groups-of-matrices/linear-flow.md)
- [Martingale problems](martingale-problems-generic-definition.md)
- [Conditional expectation given a σ-field](../../foundations/conditional-expectation-and-conditioning/conditional-expectation/conditional-expectation-given-a-sigma-field/conditional-expectation.md)

## Proof depends on

- [Extreme value theorem](../../../Topology/compactness/extreme-value-theorem/exists-is-max-on.md)
- [Fubini's theorem for iterated integrals](../../../MeasureTheory/integration/product-measures-and-iterated-integrals/iterated-integrals/integral-integral-swap.md)
- [Derivative of an interval integral at the upper endpoint](../../../Analysis/real-functions/integration/derivative-of-an-interval-integral-at-the-upper-endpoint.md)
- [The flow of a bounded linear operator solves the linear equation](../../../Analysis/ordinary-differential-equations/one-parameter-groups-of-matrices/has-deriv-at-linear-flow.md)
- [Mean value theorem for real functions](../../../Analysis/real-functions/differential-calculus/mean-value-and-taylor-theorems/mean-value-theorem.md)
- [Uniqueness of the conditional expectation](../../foundations/conditional-expectation-and-conditioning/conditional-expectation/conditional-expectation-given-a-sigma-field/ae-eq-cond-exp-of-forall-set-integral-eq.md)

## Expansion

Remaining results: joint measurability of the test processes, the evolution equation for moments restricted to a past event and the solution formula for that finite-dimensional equation.

## Sources

The conditional identity is derived here from the stated martingale assumptions. The linked definitions specify the martingale problem and the operator exponential.
