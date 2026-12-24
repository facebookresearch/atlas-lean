# Counting irreducible polynomials fixed by a scalar dilation

Let $a\in\mathbb F_q^\times$ be different from $1$, and let $k$ be its multiplicative order. For $n\ge1$, let $N_a(n)$ count the monic irreducible polynomials $f\in\mathbb F_q[X]$ of degree $n$ satisfying $f(aX)=f(X)$ in $\mathbb F_q[X]$.

If $k$ does not divide $n$, then $N_a(n)=0$. Otherwise write $n=mk$ with $m\ge1$. The count is

$$N_a(mk)=\frac{\varphi(k)}{mk}\sum_{\substack{d\mid m\\\gcd(d,k)=1}}\mu(d)\bigl(q^{m/d}-1\bigr).$$

Here $d$ ranges over positive divisors of $m$ coprime to $k$, $\varphi$ denotes Euler's totient function, and $\mu$ is the arithmetic Möbius function.

## Depends on

- [The Galois field with pⁿ elements](../../../FieldTheory/finite-fields/finite-field-existence.md)
- [Order of an element of a group](../../../GroupTheory/orders-and-spectra/element-orders/order-of-an-element.md)
- [Polynomials in one variable over a semiring](../../../Algebra/polynomials/univariate-polynomial-arithmetic/polynomial-ring.md)
- [Irreducible elements in a monoid](../../../Algebra/divisibility-and-gcd/irreducible-elements.md)
- [Euler's totient function](../../../NumberTheory/arithmetic-functions/divisor-totient-functions/euler-s-totient-function/euler-totient.md)
- [Möbius function](../../../NumberTheory/arithmetic-functions/multiplicative-functions/mobius-and-von-mangoldt-functions/m-bius-inversion-for-arithmetic-functions/mobius-function.md)

## Proof depends on

- [The fixed polynomials of a scalar dilation](composition-with-the-orbit-polynomial.md)
- [Degrees of polynomials fixed by a scalar dilation](fixed-degrees.md)
- [Polynomial shift](../../../Analysis/special-functions/bernoulli-polylog-clausen/inverting-shift-and-difference-operators/chapter5-polynomial-shift.md), for the change from $g(X^k-1)$ to $F(X^k)$ in the enumeration.

## Expansion

Formalize the reduction to counting irreducible compositions $F(X^k)$ and the enumeration formula invoked just before Theorem 3.2 in Reis, §3.1, p. 1092.

## Related results

- [Counting irreducible polynomials fixed by translations](https://github.com/facebookresearch/atlas-lean/blob/90be4b5d88069436b2571ab802230baa101a7816/graph/roadmap/RingTheory/invariant-theory/translation-invariant-polynomials-over-finite-fi/count-of-fixed-irreducibles.md)

## Sources

- T. Garefalakis’s count, as presented by Lucas Reis, [*The action of GL₂(𝔽q) on irreducible polynomials over 𝔽q, revisited*](https://doi.org/10.1016/j.jpaa.2017.06.008), *Journal of Pure and Applied Algebra* 222 (2018), 1087–1094, §3.1, Theorem 3.2 and the preceding paragraph, p. 1092; read as [arXiv:1608.03915v2](https://arxiv.org/abs/1608.03915v2), §3.1 (beginning on p. 5), Theorem 4, p. 6. Reis attributes this formula to [3, Theorem 4].
