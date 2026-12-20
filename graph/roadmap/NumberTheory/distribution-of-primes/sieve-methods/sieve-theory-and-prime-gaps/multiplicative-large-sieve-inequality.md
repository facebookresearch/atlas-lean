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

## Expansion

Break the proof into: (1) expressing each primitive Dirichlet character $\chi$ modulo $q$ via its Gauss sum $\tau(\chi) = \sum_{a \pmod q} \chi(a) e^{2\pi i a/q}$ satisfying $|\tau(\chi)|^2 = q$ and the Fourier expansion $\chi(n) = \frac{1}{\tau(\bar{\chi})} \sum_{a \pmod q} \bar{\chi}(a) e^{2\pi i a n / q}$; (2) applying character orthogonality modulo $q$ to obtain $\frac{q}{\varphi(q)} \sum_{\chi \pmod q}^* \bigl|\sum_n a_n \chi(n)\bigr|^2 \le \sum_{\substack{1 \le a \le q \\ \gcd(a, q) = 1}} \bigl|\sum_n a_n e^{2\pi i a n / q}\bigr|^2$; and (3) applying the additive large sieve inequality at the $1/Q^2$-well-spaced Farey fractions $\{a/q : 1 \le q \le Q,\, 1 \le a \le q,\, \gcd(a, q) = 1\}$ with the sharp constant $N - 1 + Q^2$ of Montgomery and Vaughan (1973, Theorem 2).

## Sources

- H. L. Montgomery and R. C. Vaughan, *The large sieve*, [Mathematika 20 (1973), no. 2, 119–134](https://personal.science.psu.edu/rcv4/personal/Publications/large_sieve.pdf), Theorem 2 and Section 2.
- H. Davenport, [*Multiplicative Number Theory*](https://doi.org/10.1007/978-1-4757-5927-3), 3rd ed., Springer GTM 74 (2000), Chapter 27, p. 160.
- H. Iwaniec and E. Kowalski, [*Analytic Number Theory*](https://doi.org/10.1090/coll/053), AMS Colloquium Publications 53 (2004), Theorem 7.13, p. 179.
