# Lubotzky–Phillips–Sarnak theorem: explicit Ramanujan graphs of large girth

Explicit infinite families of $(p+1)$-regular Cayley graphs of projective linear groups over finite fields achieve the optimal Ramanujan spectral bound and logarithmic girth simultaneously.

**Theorem (Lubotzky, Phillips, and Sarnak, 1988; Margulis, 1988).** Let $p$ and $q$ be distinct odd primes with $p \equiv q \equiv 1 \pmod 4$. Let $S_{p, q} \subset \mathrm{PGL}_2(\mathbb{F}_q)$ be the symmetric generating set of size $p + 1$ obtained by reducing the $p + 1$ primitive integer quaternions $\alpha = a_0 + a_1 i + a_2 j + a_3 k$ with $a_0^2 + a_1^2 + a_2^2 + a_3^2 = p$, $a_0 > 0$ odd, and $a_1, a_2, a_3$ even modulo $q$ via a square root of $-1$ in $\mathbb{F}_q$. When the Legendre symbol satisfies $\left(\frac{p}{q}\right) = 1$, every element of $S_{p, q}$ has square determinant $p$ in $\mathbb{F}_q^{\times}$ and hence lies in $\mathrm{PSL}_2(\mathbb{F}_q)$; define $X^{p, q} = \mathrm{Cay}(\mathrm{PSL}_2(\mathbb{F}_q), S_{p, q})$ when $\left(\frac{p}{q}\right) = 1$, and $X^{p, q} = \mathrm{Cay}(\mathrm{PGL}_2(\mathbb{F}_q), S_{p, q})$ when $\left(\frac{p}{q}\right) = -1$. Then:

1. $X^{p, q}$ is a connected $(p+1)$-regular graph: non-bipartite of order $n = q(q^2 - 1)/2$ when $\left(\frac{p}{q}\right) = 1$, and bipartite of order $n = q(q^2 - 1)$ when $\left(\frac{p}{q}\right) = -1$.
2. Every eigenvalue $\lambda \neq \pm(p + 1)$ of the adjacency matrix of $X^{p, q}$ satisfies the Ramanujan bound $|\lambda| \le 2\sqrt{p}$.
3. The girth of $X^{p, q}$ satisfies $g(X^{p, q}) \ge 2 \log_p q = \frac{2}{3} \log_p n - O(1)$ when $\left(\frac{p}{q}\right) = 1$, and $g(X^{p, q}) \ge 4 \log_p q - \log_p 4 = \frac{4}{3} \log_p n - O(1)$ when $\left(\frac{p}{q}\right) = -1$.

## Depends on

- [Ramanujan graphs and bipartite Ramanujan graphs](../../../algebraic-graph-theory/graph-spectra/interlacing-families-and-ramanujan-lifts/ramanujan-graphs-and-bipartite-ramanujan-graphs.md)
- [Cayley digraph](../../../algebraic-graph-theory/part-01/directed-cayley-graph.md)

## Proof depends on

None.

## Expansion

Formalize Hamilton's integral quaternion algebra, Jacobi's four-square theorem counting the $p + 1$ primitive norm-$p$ quaternions, and the quotient of the $(p+1)$-regular Bruhat–Tits tree $T_p$ of $\mathrm{PGL}_2(\mathbb{Q}_p)$ by the principal congruence subgroup $\Gamma(2q)$ (Lubotzky, Phillips, and Sarnak, 1988, Section 3). Prove: (1) the girth lower bounds from the fact that any reduced cycle of length $k$ corresponds to a non-scalar quaternion $\alpha \equiv \pm 1 \pmod{2q}$ of norm $p^k$ (forcing $4q^2 \le p^k$ in general and $4q^2 \le p^{k/2}$ for the bipartite even-length case); and (2) the Ramanujan spectral bound by identifying the adjacency operator of $X^{p, q}$ with the $p$-th Hecke operator $T_p$ on weight-$2$ cusp forms via the Jacquet–Langlands correspondence and invoking Deligne's / Eichler's proof of the Ramanujan–Petersson bound $|a_p| \le 2\sqrt{p}$.

## Sources

- A. Lubotzky, R. Phillips, and P. Sarnak, "Ramanujan graphs", *Combinatorica* 8(3) (1988), 261–277, Section 3.
- G. A. Margulis, "Explicit group-theoretic constructions of combinatorial schemes and their application to the design of expanders and concentrators", *Problems of Information Transmission* 24(1) (1988), 39–46.
