# Big Witt ghost coordinates from the logarithmic derivative

Let $A$ be a commutative ring with identity, and let $a=(a_d)_{d\ge 1}$
be a big Witt vector indexed by all positive integers. Write $g=\gamma_A(a)$
for its Euler product in $1+tA[[t]]$. For $g=\sum_{k\ge 0}c_kt^k$ use the
formal derivative $g'=\sum_{k\ge 1} k c_k t^{k-1}$.

The identity attributed to Hesselholt is

$$
t g'(t)g(t)^{-1}=\sum_{n\ge 1} w_n(a)t^n,
\qquad w_n(a)=\sum_{d\mid n}d\,a_d^{n/d}.
$$

Here $w_n$ is the $n$th big Witt ghost coordinate, with the sum over all
positive divisors of $n$. The integers act in $A$. The inverse is the
multiplicative inverse of $g$; the formula uses no division by integers.

## Depends on

- [Commutative ring with identity](../../../../../Algebra/rings-and-fields/commutative-ring-with-identity.md)
- [The big Witt ring determined by its ghost polynomials](../binomial-rings-and-integer-valued-polynomials/big-witt-ring-and-ghost-components.md)
- [The Euler-product map on big Witt vectors](euler-product-map.md)
- [Units of the power series ring](../../../../formal-power-series/units-order-and-completion/unit-criterion.md)
- [Formal differentiation in one chosen variable](../../../../formal-power-series/partial-derivatives-of-multivariate-power-series/formal-partial-derivative/first-partial-as-a-derivation.md), with $t$ the only variable

## Proof depends on

- [The coefficient shift for one formal partial derivative](../../../../formal-power-series/partial-derivatives-of-multivariate-power-series/formal-partial-derivative/coefficient-of-a-first-partial.md), to work degree by degree
- [The partial derivative of the inverse of a unit series](../../../../formal-power-series/partial-derivatives-of-multivariate-power-series/formal-partial-derivative/differentiating-a-unit-inverse.md)
- [The power rule for a formal partial derivative](../../../../formal-power-series/partial-derivatives-of-multivariate-power-series/formal-partial-derivative/power-rule-for-a-first-partial.md)
- [Formal geometric series with zero constant coefficient](../../../../formal-power-series/majorants-convergence-and-coefficient-bounds/formal-geometric-series.md), for the contribution of each divisor

## Sources

- Lars Hesselholt, *The big de Rham–Witt complex*, *Acta Mathematica* **214** (2015), no. 1, 135–207, DOI `10.1007/s11511-015-0124-y`. [arXiv:1006.3125v3](https://arxiv.org/pdf/1006.3125v3), §1, Proposition 1.14 and its proof, pp. 14–15, including the commutative diagram (not read; unverified).
