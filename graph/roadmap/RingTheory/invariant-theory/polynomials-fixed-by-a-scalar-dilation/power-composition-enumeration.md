# Counting irreducible power compositions

Let $q$ be a prime power, let $a\in\mathbb F_q^\times\setminus\{1\}$ have multiplicative order $k$, and let $m\ge 1$ be an integer. Let $L_q(m,k)$ be the number of monic irreducible polynomials in $\mathbb F_q[X]$ of the form $F(X^k)$ with $F\in\mathbb F_q[X]$ of degree $m$. Then

$$L_q(m,k)=\frac{\varphi(k)}{mk}\sum_{\substack{d\mid m\\\gcd(d,k)=1}}\mu(d)\bigl(q^{m/d}-1\bigr).$$

The sum is over positive divisors $d$ of $m$ coprime to $k$. Here $\varphi$ is Euler's totient function and $\mu$ is the arithmetic Möbius function. The sum is signed and the division is exact.

## Depends on

- [The Galois field with pⁿ elements](../../../FieldTheory/finite-fields/finite-field-existence.md)
- [Order of an element of a group](../../../GroupTheory/orders-and-spectra/element-orders/order-of-an-element.md)
- [Polynomials in one variable over a semiring](../../../Algebra/polynomials/univariate-polynomial-arithmetic/polynomial-ring.md)
- [Irreducible elements in a monoid](../../../Algebra/divisibility-and-gcd/irreducible-elements.md)
- [Euler's totient function](../../../NumberTheory/arithmetic-functions/divisor-totient-functions/euler-s-totient-function/euler-totient.md)
- [Möbius function](../../../NumberTheory/arithmetic-functions/multiplicative-functions/mobius-and-von-mangoldt-functions/m-bius-inversion-for-arithmetic-functions/mobius-function.md)

## Proof depends on

- [A root test for irreducible power compositions](power-composition-root-test.md), which characterizes the roots of the outer polynomials that contribute.
- [Counting full-degree elements with a primitive power](full-degree-primitive-power-count.md), which evaluates the number of such roots.

## Proof

The leading coefficient of $F(X^k)$ is that of $F$. A nontrivial factorization of $F$ would give a factorization of $F(X^k)$ into positive-degree factors. Therefore each counted polynomial has a monic irreducible outer polynomial $F$, and distinct outer polynomials give distinct compositions because substitution multiplies each exponent by $k$.

Each such $F$ has exactly $m$ distinct roots in $\mathbb F_{q^m}$, all of degree $m$ over $\mathbb F_q$: a root generates a field of size $q^m$, so $F$ divides $X^{q^m}-X$, which splits there with distinct roots. The root test shows that all $m$ roots satisfy the condition defining $C_q(m,k)$, the full-degree element count. Conversely, each element counted by $C_q(m,k)$ gives a unique monic minimal polynomial $F$ of degree $m$ with $F(X^k)$ irreducible, by the same test. Thus $mL_q(m,k)=C_q(m,k)$. Substituting the full-degree element count gives the stated formula.

## Sources

- Lucas Reis, [*The action of GL₂(𝔽q) on irreducible polynomials over 𝔽q, revisited*](https://doi.org/10.1016/j.jpaa.2017.06.008) (2018), read as [arXiv:1608.03915v2](https://arxiv.org/pdf/1608.03915v2) (2016), §3.1, p. 6, the paragraph defining $L(n,k)$ and Theorem 4. Reis invokes S. D. Cohen's Theorem 3 for the composition count; the proof above derives the count from the linked root test and element count.
