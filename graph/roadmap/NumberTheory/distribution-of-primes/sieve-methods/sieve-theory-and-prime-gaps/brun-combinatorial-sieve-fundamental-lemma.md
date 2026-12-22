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

- [Möbius function](../../../arithmetic-functions/multiplicative-functions/mobius-and-von-mangoldt-functions/m-bius-inversion-for-arithmetic-functions/mobius-function.md)

## Proof depends on

- [Möbius function](../../../arithmetic-functions/multiplicative-functions/mobius-and-von-mangoldt-functions/m-bius-inversion-for-arithmetic-functions/mobius-function.md)
- [Möbius inversion](../../../arithmetic-functions/multiplicative-functions/mobius-and-von-mangoldt-functions/m-bius-inversion-for-arithmetic-functions/mobius-inversion.md)

## Expansion

Break the proof into: (1) constructing Brun's pure sieve truncation $\sum_{d \mid n,\, \omega(d) \le 2r} \mu(d) \ge \mathbf{1}_{n = 1} \ge \sum_{d \mid n,\, \omega(d) \le 2r - 1} \mu(d)$ and its dyadic-block combinatorial refinement (Brun–Hooley / Rosser–Iwaniec weights $\lambda_d^\pm$ supported on $d \mid P(z)$, $d < D$); (2) verifying the fundamental sieve inequalities $(\lambda^- * 1)(n) \le \mathbf{1}_{n = 1} \le (\lambda^+ * 1)(n)$ for every $n \mid P(z)$ via the Buchstab identity; (3) bounding the main-term error $\sum_{d \mid P(z)} \lambda_d^\pm g(d) - V(z)$ by $O_{\kappa, K}(V(z) e^{-s})$ using the one-sided dimension hypothesis; and (4) summing over $d \mid P(z)$, $d < D$ to yield the stated remainder bound.

## Sources

- V. Brun, *Le crible d'Eratosthène et le théorème de Goldbach*, Skr. Vidensk. Selsk. Kristiania I (1920), no. 3, 1–36.
- H. Halberstam and H.-E. Richert, [*Sieve Methods*](https://store.doverpublications.com/products/9780486479392), Academic Press (1974; Dover reprint 2011), Theorem 2.5, pp. 82–85.
- J. Friedlander and H. Iwaniec, [*Opera de Cribro*](https://doi.org/10.1090/coll/057), AMS Colloquium Publications 57 (2010), Theorem 6.1 and Corollary 6.2, pp. 62–65.
