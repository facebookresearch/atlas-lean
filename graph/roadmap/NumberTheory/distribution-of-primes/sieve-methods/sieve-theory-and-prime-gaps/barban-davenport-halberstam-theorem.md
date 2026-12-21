# Barban–Davenport–Halberstam mean-square theorem for primes in progressions

For any $A > 0$ and $Q$ between $x(\log x)^{-A}$ and $x$, the mean square of the Chebyshev error $\psi(x; q, a) - x/\varphi(q)$ summed over all reduced residue classes modulo $q \le Q$ is bounded by $O_A(Q x \log x)$.

Let $\psi(x; q, a) := \sum_{\substack{n \le x \\ n \equiv a \pmod q}} \Lambda(n)$ denote Chebyshev's function in the residue class $a \pmod q$, and let $\theta(x; q, a) := \sum_{\substack{p \le x \\ p \equiv a \pmod q}} \log p$. Then for every real number $A > 0$, there exists a constant $C_A > 0$ such that for every real $x \ge 2$ and every $Q$ with $x (\log x)^{-A} \le Q \le x$,

$$
\sum_{q \le Q} \sum_{\substack{a = 1 \\ \gcd(a, q) = 1}}^{q} \left(\psi(x; q, a) - \frac{x}{\varphi(q)}\right)^2 \le C_A\, Q x \log x
$$

(and the same upper bound holds with $\theta(x; q, a)$ in place of $\psi(x; q, a)$). In the range $x (\log x)^{-A} \le Q \le x$, Montgomery (1970) refined this upper bound to an asymptotic formula with leading term $Q x \log Q$.

## Depends on

- [Chebyshev's psi function in a residue class](../../primes-in-progressions/prime-number-theorem-for-arithmetic-progressions/psi-residue-class.md)
- [Euler's totient function](../../../arithmetic-functions/divisor-totient-functions/euler-s-totient-function/euler-totient.md)

## Proof depends on

- [Chebyshev's psi function in a residue class](../../primes-in-progressions/prime-number-theorem-for-arithmetic-progressions/psi-residue-class.md)
- [Multiplicative large sieve inequality for primitive Dirichlet characters](multiplicative-large-sieve-inequality.md)
- [Siegel–Walfisz theorem for Chebyshev's function in residue classes](../../primes-in-progressions/siegel-walfisz-theorem/siegel-walfisz.md)

## Expansion

Break the proof into: (1) expanding the inner sum over $(a, q) = 1$ via Dirichlet character orthogonality into $\frac{1}{\varphi(q)} \sum_{\chi \ne \chi_0 \pmod q} |\psi(x, \chi)|^2 + O(x^2 (\log x)^{-2A})$ using the Prime Number Theorem for the principal character; (2) splitting moduli into small conductors $q_1 \le (\log x)^B$ (controlled individually by the Siegel–Walfisz theorem) and large conductors $(\log x)^B < q_1 \le Q$; (3) reducing non-primitive characters to their inducing primitive characters $\chi^* \pmod{q_1}$ at a negligible prime-divisor loss; and (4) applying the multiplicative large sieve inequality to $\sum_{q_1 \le Q} \frac{q_1}{\varphi(q_1)} \sum_{\chi^* \pmod{q_1}}^* |\psi(x, \chi^*)|^2 \le (x + Q^2)\sum_{n \le x} \Lambda(n)^2 \ll (x + Q^2) x \log x$ and summing over multiples $q = q_1 r \le Q$.

## Sources

- H. Davenport and H. Halberstam, *Primes in arithmetic progressions*, [Michigan Math. J. 13 (1966), 485–489](https://doi.org/10.1307/mmj/1028999608).
- H. L. Montgomery, *Primes in arithmetic progressions*, [Michigan Math. J. 17 (1970), 33–39](https://doi.org/10.1307/mmj/1029000373), Theorem 1.
- H. Davenport, [*Multiplicative Number Theory*](https://doi.org/10.1007/978-1-4757-5927-3), 3rd ed., Springer GTM 74 (2000), Chapter 29, pp. 169–171.
