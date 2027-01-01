# Reductions between Gap-Hamming Distance problems

Widening the gap, repeating the inputs and padding them give reductions between Gap-Hamming Distance problems with different lengths, thresholds and gaps.

For integers $n\ge1$, real $t$ and real $g\ge0$, let $\mathrm{GHD}_{n,t,g}$ be the partial function on $\{0,1\}^n \times \{0,1\}^n$ with value $0$ if $\Delta(x, y) \le t - g$, value $1$ if $\Delta(x, y) > t + g$, and undefined otherwise, where $\Delta$ is the Hamming distance. Write $R$ for [randomized communication complexity](promise-rand-complexity.md) with error $1/3$.

**Theorem (Chakrabarti and Regev).** For all integers $n, k, \ell, m$ and reals $t, g, g' \in [0, n]$ with $n, k > 0$, $\ell, m \ge 0$ and $g' \ge g$:

1. $R(\mathrm{GHD}_{n,t,g'}) \le R(\mathrm{GHD}_{n,t,g})$;
2. $R(\mathrm{GHD}_{n,t,g}) \le R(\mathrm{GHD}_{kn,kt,kg})$;
3. $R(\mathrm{GHD}_{n,t,g}) \le R(\mathrm{GHD}_{n+\ell+m,\,t+\ell,\,g})$, padding the inputs with $\ell$ coordinates on which they differ and $m$ on which they agree.

## Depends on

- [Randomized communication complexity of a promise problem](promise-rand-complexity.md)

## Sources

- A. Chakrabarti and O. Regev, "An optimal lower bound on the communication complexity of Gap-Hamming-Distance", *SIAM Journal on Computing* 41(5):1299–1317, 2012, [https://doi.org/10.1137/120861072](https://doi.org/10.1137/120861072); read in arXiv:1009.3460, whose numbering is used here: Section 2.4 (the definition of $\mathrm{GHD}_{n,t,g}$) and Section 4, Lemma 4.1, parts (1)–(3), with their proofs.
