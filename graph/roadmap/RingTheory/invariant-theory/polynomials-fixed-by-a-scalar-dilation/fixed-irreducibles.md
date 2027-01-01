# Counting irreducible polynomials fixed by a scalar dilation

Let $q$ be a prime power, let $a\in\mathbb F_q^\times\setminus\{1\}$, and let $k$ be the multiplicative order of $a$. For each positive integer $n$, let $N_a(n)$ be the number of monic irreducible polynomials $f\in\mathbb F_q[X]$ of degree $n$ satisfying $f(aX)=f(X)$ as a polynomial identity.

If $k\nmid n$, then $N_a(n)=0$. If $n=mk$ for a positive integer $m$, then

$$N_a(mk)=\frac{\varphi(k)}{mk}\sum_{\substack{d\mid m\\\gcd(d,k)=1}}\mu(d)\bigl(q^{m/d}-1\bigr).$$

The sum is over positive divisors $d$ of $m$ coprime to $k$. Here $\varphi$ is Euler's totient function and $\mu$ is the arithmetic Möbius function. The sum is signed and the division is exact.

## Depends on

- [The Galois field with pⁿ elements](../../../FieldTheory/finite-fields/finite-field-existence.md)
- [Order of an element of a group](../../../GroupTheory/orders-and-spectra/element-orders/order-of-an-element.md)
- [Polynomials in one variable over a semiring](../../../Algebra/polynomials/univariate-polynomial-arithmetic/polynomial-ring.md)
- [Irreducible elements in a monoid](../../../Algebra/divisibility-and-gcd/irreducible-elements.md)
- [Euler's totient function](../../../NumberTheory/arithmetic-functions/divisor-totient-functions/euler-s-totient-function/euler-totient.md)
- [Möbius function](../../../NumberTheory/arithmetic-functions/multiplicative-functions/mobius-and-von-mangoldt-functions/m-bius-inversion-for-arithmetic-functions/mobius-function.md)

## Proof depends on

- [Degrees of polynomials fixed by a scalar dilation](fixed-degrees.md), which rules out positive degrees not divisible by $k$.
- [Power compositions and dilation-fixed irreducibles](power-composition-correspondence.md), which identifies the fixed irreducibles of degree $mk$ with the irreducible power compositions counted below.
- [Counting irreducible power compositions](power-composition-enumeration.md), which evaluates that count.

## Proof

The fixed-polynomial characterization gives the degree restriction. In a degree $mk$, the correspondence identifies $N_a(mk)$ with the number of monic irreducible polynomials of the form $F(X^k)$ with $F$ of degree $m$. Applying the power-composition count gives the formula.

## Related results

- [Counting irreducible polynomials fixed by translations](https://github.com/facebookresearch/atlas-lean/blob/90be4b5d88069436b2571ab802230baa101a7816/graph/roadmap/RingTheory/invariant-theory/translation-invariant-polynomials-over-finite-fi/count-of-fixed-irreducibles.md)

## Sources

- T. Garefalakis's count as presented by Lucas Reis, [*The action of GL₂(𝔽q) on irreducible polynomials over 𝔽q, revisited*](https://doi.org/10.1016/j.jpaa.2017.06.008), *Journal of Pure and Applied Algebra* 222 (2018), 1087–1094; read as [arXiv:1608.03915v2](https://arxiv.org/pdf/1608.03915v2) (2016), §3.1, p. 6, Theorem 4 and the preceding paragraph. Reis attributes the dilation count to [3, Theorem 4].
