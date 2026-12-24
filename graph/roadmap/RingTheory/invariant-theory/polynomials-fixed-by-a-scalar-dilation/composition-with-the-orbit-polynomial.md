# The fixed polynomials of a scalar dilation

Let $\mathbb F_q$ be a finite field, and let $a\in\mathbb F_q^\times$ with $a\ne 1$ have multiplicative order $k$. Write $P_a(X)=\prod_{i=0}^{k-1}(X-a^i)$ for the orbit polynomial of $1$.

A polynomial $f\in\mathbb F_q[X]$ satisfies $f(aX)=f(X)$ if and only if there exists $g\in\mathbb F_q[X]$ such that

$$
f(X)=g(P_a(X))=g(X^k-1).
$$

The identities are in the polynomial ring, not just equalities of functions on $\mathbb F_q$. The equivalence also holds for constants, even the zero polynomial.

## Depends on

- [The Galois field with pⁿ elements](../../../FieldTheory/finite-fields/finite-field-existence.md)
- [Order of an element of a group](../../../GroupTheory/orders-and-spectra/element-orders/order-of-an-element.md)
- [Polynomials in one variable over a semiring](../../../Algebra/polynomials/univariate-polynomial-arithmetic/polynomial-ring.md)
- [The orbit polynomial of a scalar dilation](orbit-polynomial.md)
- [Substitution of one univariate polynomial into another](../../../Algebra/polynomials/univariate-polynomial-arithmetic/functional-decomposition-of-polynomials/composition.md)

## Proof depends on

- [The orbit product equals $X^k-1$](orbit-product.md)
- [A fixed polynomial is constant on the orbit of one](orbit-values.md)
- [The integer powers of a group element that equal the identity are the multiples of its order](../../../GroupTheory/orders-and-spectra/element-order-divides-exponent.md)
- [Degree gives Euclidean division over a field](../../../Algebra/polynomials/univariate-polynomial-arithmetic/euclidean-division-over-a-field.md)
- [A polynomial over an integral domain has at most as many roots as its degree](../../../Algebra/zeros-of-polynomials/card-roots-le-degree.md)
- [Cancellation in a domain](../../../Algebra/rings-and-fields/domain.md)
- [Division by a nonconstant polynomial lowers degree](degree-of-quotient.md), with dividend $f(X)-f(1)$ and divisor $P_a(X)$ for nonconstant $f$.
- [Induction on polynomial degree](degree-induction.md)

## Sources

- Lucas Reis, [*The action of GL₂(𝔽q) on irreducible polynomials over 𝔽q*](https://arxiv.org/pdf/1608.03915v2), arXiv:1608.03915v2 (2016), §3.1, pp. 5–6, Theorem 3 on p. 6. The reference there to Theorem 1 is to §2, p. 3, equation (1) and the surrounding argument for translations. Published as *The action of GL₂(𝔽q) on irreducible polynomials over 𝔽q, revisited*, Journal of Pure and Applied Algebra 222 (2018), 1087–1094.
