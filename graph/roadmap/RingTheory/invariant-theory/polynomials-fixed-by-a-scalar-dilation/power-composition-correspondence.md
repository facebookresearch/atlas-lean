# Power compositions and dilation-fixed irreducibles

Let $q$ be a prime power, let $a\in\mathbb F_q^\times\setminus\{1\}$ have multiplicative order $k$, and let $m\ge 1$ be an integer. The map $F\mapsto F(X^k)$ is a bijection from the monic polynomials $F\in\mathbb F_q[X]$ of degree $m$ for which $F(X^k)$ is irreducible to the monic irreducible polynomials $H\in\mathbb F_q[X]$ of degree $mk$ satisfying $H(aX)=H(X)$ as a polynomial identity.

## Depends on

- [The Galois field with pⁿ elements](../../../FieldTheory/finite-fields/finite-field-existence.md)
- [Order of an element of a group](../../../GroupTheory/orders-and-spectra/element-orders/order-of-an-element.md)
- [Polynomials in one variable over a semiring](../../../Algebra/polynomials/univariate-polynomial-arithmetic/polynomial-ring.md)
- [Irreducible elements in a monoid](../../../Algebra/divisibility-and-gcd/irreducible-elements.md)

## Proof depends on

- [The fixed polynomials of a scalar dilation](composition-with-the-orbit-polynomial.md), for the representation $H(X)=g(X^k-1)$.
- [Polynomial shift](../../../Analysis/special-functions/bernoulli-polylog-clausen/inverting-shift-and-difference-operators/chapter5-polynomial-shift.md), for the inverse shifts by $-1$ and $1$.

## Proof

A monic $F$ of degree $m$ gives a monic $F(X^k)$ of degree $mk$. It is fixed because $(aX)^k=X^k$. The substitution is injective: the coefficient of $X^{ki}$ in the image is the coefficient of $X^i$ in $F$, for every nonnegative integer $i$.

Conversely, the fixed-polynomial characterization writes $H(X)=g(X^k-1)$ with $g\in\mathbb F_q[X]$. The inner polynomial is monic of degree $k$, so $g$ is monic of degree $m$. Put $F(X)=g(X-1)$; the inverse change is $g(X)=F(X+1)$. The shift preserves degree and leading coefficient, and $F(X^k)=H(X)$, so $F$ belongs to the domain of the bijection. A factorization of either outer polynomial into positive-degree factors would give such a factorization of $H$ after the corresponding substitution; irreducibility of the composition is the condition being counted, not merely irreducibility of the outer polynomial.

## Sources

- Lucas Reis, [*The action of GL₂(𝔽q) on irreducible polynomials over 𝔽q, revisited*](https://doi.org/10.1016/j.jpaa.2017.06.008) (2018), read as [arXiv:1608.03915v2](https://arxiv.org/pdf/1608.03915v2) (2016), §3.1, p. 6, Theorem 3 and the paragraph introducing $L(n,k)$ immediately before Theorem 4.
