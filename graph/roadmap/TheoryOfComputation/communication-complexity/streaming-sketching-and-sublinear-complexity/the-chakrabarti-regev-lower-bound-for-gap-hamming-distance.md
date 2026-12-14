# Chakrabarti–Regev lower bound for Gap-Hamming Distance

The two-way promise randomized communication complexity of $\mathrm{GHD}_{n, g}$ satisfies $R_{1/3}(\mathrm{GHD}_{n, g}) = \Omega(\min(n, n^2 / g^2))$ for $g \ge c_1\sqrt{n}$, with an absolute constant $c_1 > 0$, and in particular $R_{1/3}(\mathrm{GHD}_{n, c_1\sqrt{n}}) = \Omega(n)$.

There exist absolute constants $c_1, c_2 > 0$ such that for every integer $n \ge 1$ and every gap parameter $g$ satisfying $c_1 \sqrt{n} \le g \le n/2$, the two-way public-coin promise randomized communication complexity of $\mathrm{GHD}_{n, g}$ with error at most $1/3$ satisfies

$$
R_{1/3}(\mathrm{GHD}_{n, g}) \ge c_2 \min\!\left(n, \frac{n^2}{g^2}\right).
$$

In particular, at the gap $g = c_1\sqrt{n}$, of the order of the standard deviation of $\Delta(x, y)$ on uniform inputs, every multi-round bounded-error randomized protocol requires $\Omega(n)$ bits of communication.

## Depends on

- [Gap-Hamming Distance promise problem](gap-hamming-distance-problem.md)
- [Randomized communication complexity of a promise problem](promise-rand-complexity.md)

## Proof depends on

- [Gap-Hamming Distance at gap √n needs linear randomized communication](gap-hamming-distance-at-gap-sqrt-n-needs-linear-communication.md)
- [Reductions between Gap-Hamming Distance problems](reductions-between-gap-hamming-distance-problems.md)

## Proof sketch

Chakrabarti and Regev prove the bound for $\mathrm{GHD}_{n,n/2,g}$ of [the reductions page](reductions-between-gap-hamming-distance-problems.md) (Proposition 4.4), from the bound at gap $\sqrt n$ and part (2) of their Lemma 4.1. That function agrees with $\mathrm{GHD}_{n, g}$ except on pairs at distance exactly $n/2 + g$, where it is undefined, so a protocol for $\mathrm{GHD}_{n, g}$ also computes it.

## Sources

- A. Chakrabarti and O. Regev, "An optimal lower bound on the communication complexity of Gap-Hamming-Distance", *SIAM Journal on Computing* 41(5):1299–1317, 2012, Proposition 4.4 with its proof, [https://doi.org/10.1137/120861072](https://doi.org/10.1137/120861072); read in arXiv:1009.3460, whose numbering is used here.
- A. A. Sherstov, "The communication complexity of Gap Hamming Distance", *Theory of Computing* 8(8):197–208, 2012, [https://doi.org/10.4086/toc.2012.v008a008](https://doi.org/10.4086/toc.2012.v008a008).
