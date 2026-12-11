# The universal Hurwitz lift of a ring homomorphism

Let $R,S$ be commutative rings with identity and let $d:R\to R$ be a derivation. For every unital ring homomorphism $f:R\to S$ there is exactly one unital ring homomorphism $F:R\to H(S)$ such that $(F(r))_0=f(r)$ for all $r$ and $D\circ F=F\circ d$, where $D$ shifts Hurwitz coefficients to the left. Its coefficient of index $n$ is

$$
(F(r))_n=f(d^n(r)),\qquad n\geq0,
$$

with $d^0$ the identity. Taking the zeroth coefficient gives the natural bijection from differential homomorphisms $(R,d)\to(H(S),D)$ to ring homomorphisms $R\to S$.

## Depends on

- [Commutative ring with identity: a ring whose multiplication is commutative and has an identity element 1](../../../Algebra/rings-and-fields/commutative-ring-with-identity.md)
- [The Hurwitz series algebra on sequences](the-sequence-algebra.md)
- [The left shift is a derivation for Hurwitz multiplication](the-shift-derivation.md)
- [Constant coefficient of the binomial product](../../../Algebra/polynomials/binomial-convolutions-of-rational-power-series/constant-coeff-binomial-product.md)

## Proof depends on

- [Leibniz rule for iterated derivations](../../algebras-and-differentials/iterated-derivations-and-the-leibniz-rule/iterated-leibniz-rule/iterate-mul.md)
- [Coefficients of the binomial product](../../../Algebra/polynomials/binomial-convolutions-of-rational-power-series/coeff-binomial-product.md)
- [The left shift is a derivation for Hurwitz multiplication](the-shift-derivation.md)
- [Constant coefficient of the binomial product](../../../Algebra/polynomials/binomial-convolutions-of-rational-power-series/constant-coeff-binomial-product.md)

## Expansion

The remaining inputs are differential ring homomorphisms (Ng, §2, p. 3) and the identification of each coefficient of a lift by taking zeroth coefficients after iterating the shift (Keigher–Srinivasan, Proposition 1.1, p. 2).

## Sources

- W. F. Keigher and V. R. Srinivasan, [*Linear Differential Equations and Hurwitz Series*](https://arxiv.org/pdf/1103.0170v1), arXiv:1103.0170v1, §1, Proposition 1.1, p. 2, for the natural bijection and the formula for its inverse.
- G. Ng, [*Taylor Morphisms*](https://arxiv.org/pdf/2308.11731v1), arXiv:2308.11731v1, Example 4.4, pp. 7–8, for the Hurwitz morphism formula, specialized to one derivation.
