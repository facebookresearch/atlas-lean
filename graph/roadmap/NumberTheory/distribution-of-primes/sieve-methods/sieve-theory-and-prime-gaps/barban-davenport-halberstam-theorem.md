# Barban–Davenport–Halberstam mean-square theorem for primes in progressions

For any $A > 0$ and $Q$ between $x(\log x)^{-A}$ and $x$, the mean square of the Chebyshev error $\psi(x; q, a) - x/\varphi(q)$ summed over all reduced residue classes modulo $q \le Q$ is bounded by $O_A(Q x \log x)$.

Let $\psi(x; q, a) := \sum_{\substack{n \le x \\ n \equiv a \pmod q}} \Lambda(n)$ denote Chebyshev's function in the residue class $a \pmod q$, and let $\theta(x; q, a) := \sum_{\substack{p \le x \\ p \equiv a \pmod q}} \log p$. Then for every real number $A > 0$, there exists a constant $C_A > 0$ such that for every real $x \ge 2$ and every $Q$ with $x (\log x)^{-A} \le Q \le x$,

$$
\sum_{q \le Q} \sum_{\substack{a = 1 \\ \gcd(a, q) = 1}}^{q} \left(\psi(x; q, a) - \frac{x}{\varphi(q)}\right)^2 \le C_A\, Q x \log x
$$

(and the same upper bound holds with $\theta(x; q, a)$ in place of $\psi(x; q, a)$). In the range $x (\log x)^{-A} \le Q \le x$, Montgomery (1970) refined this upper bound to an asymptotic formula with leading term $Q x \log Q$.

## Depends on

- [Chebyshev's psi function in a residue class](../../primes-in-progressions/prime-number-theorem-for-arithmetic-progressions/psi-residue-class.md) — the sum over positive integers $n$ in the class $a$ modulo $q$.
- [Von Mangoldt function](../../../arithmetic-functions/multiplicative-functions/mobius-and-von-mangoldt-functions/the-von-mangoldt-function/von-mangoldt-function.md) — the weight $\Lambda(n)$, equal to $\log p$ on positive powers of a prime $p$.
- [Euler's totient function](../../../arithmetic-functions/divisor-totient-functions/euler-s-totient-function/euler-totient.md) — the number $\varphi(q)$ of reduced classes for each positive integer $q$.

## Proof depends on

- [Orthogonality of Dirichlet characters at a unit](dirichlet-character-orthogonality.md)
- [Dirichlet characters correspond to primitive characters at divisor levels](../../../zeta-l-functions/dirichlet-l-functions/conductors-and-primitive-dirichlet-characters/equiv-primitive-inducer.md)
- [Supermultiplicativity of Euler's totient](totient-supermultiplicativity.md)
- [Two mean bounds for reciprocals of Euler's totient](../../../arithmetic-functions/divisor-totient-functions/totient-functions/reciprocal-totient-means.md)
- [Siegel–Walfisz theorem for Chebyshev's function in residue classes](../../primes-in-progressions/siegel-walfisz-theorem/siegel-walfisz.md)
- [Multiplicative large sieve inequality for primitive Dirichlet characters](multiplicative-large-sieve-inequality.md)
- [Explicit bound for the difference of the Chebyshev functions](../../prime-number-theorem/psi-sub-theta-le-sqrt-add-cbrt.md)

## Expansion

The remaining inputs are the prime-divisor error bound for induced character sums, the weighted second-moment estimates on dyadic conductor intervals and the separate asymptotic estimate for Montgomery's refinement.

## Sources

- H. Davenport and H. Halberstam, *Primes in arithmetic progressions*, [Michigan Math. J. 13 (1966), 485–489](https://doi.org/10.1307/mmj/1028999608).
- H. L. Montgomery, *Primes in arithmetic progressions*, [Michigan Math. J. 17 (1970), 33–39](https://doi.org/10.1307/mmj/1029000373), Theorem 1.
- H. Davenport, [*Multiplicative Number Theory*](https://doi.org/10.1007/978-1-4757-5927-3), 3rd ed., Springer GTM 74 (2000), Chapter 29, pp. 169–171.
