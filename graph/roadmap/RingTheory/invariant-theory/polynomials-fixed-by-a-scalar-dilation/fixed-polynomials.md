# The fixed polynomials of a scalar dilation

Let $a\in\mathbb F_q$ be different from $0$ and $1$, and let $k$ be its multiplicative order. Define

$$P_a(X)=\prod_{i=0}^{k-1}(X-a^i)=X^k-1.$$

For $f\in\mathbb F_q[X]$, the polynomial identity $f(aX)=f(X)$ holds exactly when there is a $g\in\mathbb F_q[X]$ such that

$$f(X)=g(P_a(X))=g(X^k-1).$$

In particular, the degree of every nonconstant fixed polynomial is a multiple of $k$.

## Depends on

- [The Galois field with pⁿ elements](../../../FieldTheory/finite-fields/finite-field-existence.md)
- [Order of an element of a group](../../../GroupTheory/orders-and-spectra/element-orders/order-of-an-element.md)
- [Polynomials in one variable over a semiring](../../../Algebra/polynomials/univariate-polynomial-arithmetic/polynomial-ring.md)

## Proof depends on

- [The integer powers of a group element that equal the identity are the multiples of its order](../../../GroupTheory/orders-and-spectra/element-order-divides-exponent.md), for the powers of the scalar of order $k$.
- [A polynomial over an integral domain has at most as many roots as its degree](../../../Algebra/zeros-of-polynomials/card-roots-le-degree.md), for a polynomial vanishing on the distinct powers of the scalar.

## Expansion

Formalize the orbit product and the induction on polynomial degree in Reis, §3.1, Theorem 3.1, p. 1092.

## Related results

- [The polynomial ring fixed by a translation subspace](https://github.com/facebookresearch/atlas-lean/blob/90be4b5d88069436b2571ab802230baa101a7816/graph/roadmap/RingTheory/invariant-theory/translation-invariant-polynomials-over-finite-fi/the-fixed-polynomial-ring.md)

## Sources

- Lucas Reis, [*The action of GL₂(𝔽q) on irreducible polynomials over 𝔽q, revisited*](https://doi.org/10.1016/j.jpaa.2017.06.008), *Journal of Pure and Applied Algebra* 222 (2018), 1087–1094, §3.1, Theorem 3.1, p. 1092; read as [arXiv:1608.03915v2](https://arxiv.org/abs/1608.03915v2), §3.1 (beginning on p. 5), Theorem 3, p. 6.
