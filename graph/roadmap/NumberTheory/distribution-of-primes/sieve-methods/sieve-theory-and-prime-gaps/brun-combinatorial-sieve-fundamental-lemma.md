# Brun's combinatorial sieve and fundamental lemma

Under a one-sided sieve-dimension bound of dimension $\kappa > 0$ and sifting level $D \ge z$, Brun's combinatorial sieve gives the asymptotic $S(\mathcal{A}, \mathcal{P}, z) = X V(z)(1 + O_{\kappa, K}(e^{-s})) + O(\sum_{d \mid P(z),\, d < D} |r_d|)$ where $s = \log D / \log z$.

Let $\mathcal{A}$ be a finite multiset of integers, let $\mathcal{P}$ be a set of primes, and for real $z \ge 2$ write $P(z) := \prod_{p \in \mathcal{P},\, p < z} p$ and $S(\mathcal{A}, \mathcal{P}, z) := \#\{a \in \mathcal{A} : \gcd(a, P(z)) = 1\}$ (counted with multiplicity). Let $X > 0$ be a real parameter, let $g \colon \mathbb{Z}_{\ge 1} \to [0, 1]$ be a multiplicative function supported on squarefree divisors of $P(z)$ with $g(1) = 1$ and $0 \le g(p) < 1$ for every $p \in \mathcal{P}$, and write $r_d := \#\{a \in \mathcal{A} : d \mid a\} - g(d) X$ for each $d \mid P(z)$. Suppose there exist constants $\kappa > 0$ and $K \ge 1$ such that for all real $2 \le w < z$,

$$
\prod_{\substack{p \in \mathcal{P} \\ w \le p < z}} \bigl(1 - g(p)\bigr)^{-1} \le \left(\frac{\log z}{\log w}\right)^\kappa \left(1 + \frac{K}{\log w}\right).
$$

Put $V(z) := \prod_{p \in \mathcal{P},\, p < z} (1 - g(p))$, and let $D \ge z$ with $s := \frac{\log D}{\log z} \ge 1$. Then

$$
S(\mathcal{A}, \mathcal{P}, z) = X V(z)\bigl(1 + O_{\kappa, K}(e^{-s})\bigr) + O\!\left(\sum_{\substack{d \mid P(z) \\ d < D}} |r_d|\right),
$$

with both upper and lower bounds obtained from Brun's truncated inclusion–exclusion weights $\lambda_d^\pm$ supported on $d < D$. In particular, when $s = \frac{\log D}{\log z} \to \infty$ and the remainder sum is $o(X V(z))$, the sifted count is asymptotically $X V(z)$.

## Depends on

- [Arithmetic function on the positive integers](../../../arithmetic-functions/multiplicative-functions/arithmetic-function.md)
- [Möbius function](../../../arithmetic-functions/multiplicative-functions/mobius-and-von-mangoldt-functions/m-bius-inversion-for-arithmetic-functions/mobius-function.md)

## Proof depends on

- [Möbius function](../../../arithmetic-functions/multiplicative-functions/mobius-and-von-mangoldt-functions/m-bius-inversion-for-arithmetic-functions/mobius-function.md)
- [Möbius inversion](../../../arithmetic-functions/multiplicative-functions/mobius-and-von-mangoldt-functions/m-bius-inversion-for-arithmetic-functions/mobius-inversion.md)
- [Möbius sum for the coprimality indicator](../../../arithmetic-functions/multiplicative-functions/mobius-and-von-mangoldt-functions/moebius-coprime-count/sum-ite-dvd-moebius-eq-ite-coprime.md)
- [Number of fixed-cardinality subsets](../../../../SetTheory/finite-sets/card-powerset-card.md)
- [Bonferroni inequality of even order for a count](../../../../Biology/bioinformatics/sequence-alignment/two-sequence-karlin-altschul-statistics/indicator-le-bonferroni.md)
- [Bonferroni inequality of odd order for a count](../../../../Biology/bioinformatics/sequence-alignment/two-sequence-karlin-altschul-statistics/bonferroni-le-indicator.md)

## Expansion

The following results are needed under the hypotheses above.

- **Brun's pure sieve.** For $n \mid P(z)$ and an integer $k \ge 0$, write $T_k(n) = \sum_{d \mid n,\, \omega(d) \le k} \mu(d)$, where $\omega(d)$ counts distinct prime factors. For every integer $r \ge 0$ the required bounds are $T_{2r+1}(n) \le \mathbf{1}_{n=1} \le T_{2r}(n)$.
- **Brun–Hooley block truncation.** The weights $\lambda_d^\pm$ must be supported on the divisors $d$ of $P(z)$ with $d < D$, satisfy $|\lambda_d^\pm| \le 1$ and obey, for every $n \mid P(z)$,

    $$
    \sum_{d \mid n} \lambda_d^- \le \mathbf{1}_{n=1} \le \sum_{d \mid n} \lambda_d^+.
    $$

- **Main terms.** For the same weights put $M^\pm = \sum_{d \mid P(z)} \lambda_d^\pm g(d)$. The estimates needed for some $s_0 = s_0(\kappa,K) > 1$ are

    $$
    \begin{aligned}
    s \ge s_0 &: \qquad |M^\pm - V(z)| \ll_{\kappa,K} V(z)e^{-s}, \\
    1 \le s < s_0 &: \qquad \lambda^- \equiv 0, \qquad M^+ \ll_{\kappa,K} V(z).
    \end{aligned}
    $$

    In the second range the trivial lower bound $0$ is allowed, with relative error constant $e^{s_0}$ for $M^-$.

- **Remainder bound.** For any weights satisfying the support, coefficient and divisor bounds above, the required multiset estimate is

    $$
    X M^- - R \le S(\mathcal{A},\mathcal{P},z) \le X M^+ + R,
    \qquad R = \sum_{\substack{d \mid P(z) \\ d < D}} |r_d|.
    $$

## Sources

- V. Brun, *Le crible d'Eratosthène et le théorème de Goldbach*, Skr. Vidensk. Selsk. Kristiania I (1920), no. 3, 1–36.
- H. Halberstam and H.-E. Richert, [*Sieve Methods*](https://store.doverpublications.com/products/9780486479392), Academic Press (1974; Dover reprint 2011), Theorem 2.5, pp. 82–85.
- J. Friedlander and H. Iwaniec, [*Opera de Cribro*](https://doi.org/10.1090/coll/057), AMS Colloquium Publications 57 (2010), Theorem 6.1 and Corollary 6.2, pp. 62–65.
