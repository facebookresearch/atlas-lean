# Multiplicative large sieve inequality for primitive Dirichlet characters

For any complex sequence $(a_n)_{n=M+1}^{M+N}$ and moduli $q \le Q$, the sum of squared character sums over all primitive Dirichlet characters modulo $q \le Q$ is bounded by $(N - 1 + Q^2)\sum |a_n|^2$.

Let $M \in \mathbb{Z}$, $N \in \mathbb{Z}_{\ge 1}$, and $Q \in \mathbb{Z}_{\ge 1}$, and let $a_{M+1}, \dots, a_{M+N} \in \mathbb{C}$. Then

$$
\sum_{q=1}^{Q} \frac{q}{\varphi(q)} \sum_{\chi \pmod q}^* \left|\sum_{n=M+1}^{M+N} a_n \chi(n)\right|^2
\le \bigl(N - 1 + Q^2\bigr) \sum_{n=M+1}^{M+N} |a_n|^2,
$$

where $\varphi$ is Euler's totient function and $\sum_{\chi \pmod q}^*$ runs over all primitive Dirichlet characters modulo $q$ (with the convention that the trivial character modulo $1$ is primitive, so $\varphi(1) = 1$).

This multiplicative form of the large sieve inequality is the key analytic engine behind the Bombieri–Vinogradov theorem and zero-density estimates for Dirichlet $L$-functions.

## Depends on

- [Primitive character is primitive and unique](../../../zeta-l-functions/dirichlet-l-functions/conductors-and-primitive-dirichlet-characters/primitive-character-is-primitive-and-uni.md)
- [Euler's totient function](../../../arithmetic-functions/divisor-totient-functions/euler-s-totient-function/euler-totient.md)

## Proof depends on


- [Primitive character is primitive and unique](../../../zeta-l-functions/dirichlet-l-functions/conductors-and-primitive-dirichlet-characters/primitive-character-is-primitive-and-uni.md)
- [The Montgomery–Vaughan weighted large sieve](../large-sieve/weighted-large-sieve.md)
- [Spacing of reduced fractions modulo one](farey-fraction-spacing.md)

## Expansion

1. For primitive $\chi$ modulo $q$, define $\tau(\chi)=\sum_{a=1}^q\chi(a)e^{2\pi i a/q}$ and establish both $|\tau(\chi)|^2=q$ and the Fourier formula $\chi(n)=\tau(\bar\chi)^{-1}\sum_{a=1}^q\bar\chi(a)e^{2\pi i an/q}$ for every integer $n$, including the modulus-$1$ convention in the statement.
2. Apply character orthogonality modulo each $q$ to show that the primitive-character second moment weighted by $q/\varphi(q)$ is at most $\sum_{1\le a\le q,\,\gcd(a,q)=1}|\sum_{n=M+1}^{M+N}a_n e^{2\pi i an/q}|^2$.
3. The linked spacing lemma gives separation at least $1/Q^2$ modulo one for the distinct reduced fractions with denominators at most $Q$. Identify a source for the sharp additive large sieve with constant $N-1+\delta^{-1}$ and apply it at $\delta=1/Q^2$ to the sum of the fixed-modulus bounds. For $Q=1$, the single sampling point can be handled directly by Cauchy–Schwarz. Montgomery and Vaughan's Theorem 1, equation (1.4), gives $N+\delta^{-1}$, while their Theorem 2 concerns the Brun–Titchmarsh inequality.

## Sources

- H. L. Montgomery and R. C. Vaughan, *The large sieve*, [Mathematika 20 (1973), no. 2, 119–134](https://personal.science.psu.edu/rcv4/personal/Publications/large_sieve.pdf), Theorem 2 and Section 2.
- H. Davenport, [*Multiplicative Number Theory*](https://doi.org/10.1007/978-1-4757-5927-3), 3rd ed., Springer GTM 74 (2000), Chapter 27, p. 160.
- H. Iwaniec and E. Kowalski, [*Analytic Number Theory*](https://doi.org/10.1090/coll/053), AMS Colloquium Publications 53 (2004), Theorem 7.13, p. 179.
