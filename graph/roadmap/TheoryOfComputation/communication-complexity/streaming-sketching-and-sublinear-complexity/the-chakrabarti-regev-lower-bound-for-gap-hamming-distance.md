# Chakrabarti–Regev lower bound for Gap-Hamming Distance

The two-way promise randomized communication complexity of $\mathrm{GHD}_{n, g}$ satisfies $R_{1/3}(\mathrm{GHD}_{n, g}) = \Omega(\min(n, n^2 / g^2))$ for $c_1\sqrt{n} \le g \le n/2$, with an absolute constant $c_1 > 0$, and in particular $R_{1/3}(\mathrm{GHD}_{n, c_1\sqrt{n}}) = \Omega(n)$.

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

Chakrabarti and Regev bound the strict problem $\mathrm{GHD}_{n,n/2,h}$ of [the reductions page](reductions-between-gap-hamming-distance-problems.md) for integers $1 \le h \le n$ (Proposition 4.4, whose proof applies part (2) of their Lemma 4.1 to the bound at gap $\sqrt n$, their Theorem 2.6, and sets divisibility aside). The bound for $\mathrm{GHD}_{n, g}$ is derived here from theirs by comparing the definitions. For $0 < g \le n/4$ and $n$ large, put $h = \lceil g \rceil$. The promise of $\mathrm{GHD}_{n,n/2,h}$, $\Delta \le n/2 - h$ or $\Delta > n/2 + h$, lies inside that of $\mathrm{GHD}_{n, g}$, and the two agree there, so $R_{1/3}(\mathrm{GHD}_{n, g}) \ge R_{1/3}(\mathrm{GHD}_{n,n/2,h})$; moreover $h \le 2g$ when $g \ge 1$, and $\min(n, n^2/h^2) = n = \min(n, n^2/g^2)$ when $g < 1$. For $n/4 < g \le n/2$, and for small $n$, the bound asks for only a bounded number of bits, and one bit is needed, as both answers occur, at $\Delta = 0$ and at $\Delta = n$. The argument covers every $0 < g \le n/2$, so the theorem holds with $c_1 = 1$, in particular at $g = \sqrt n$.

## Sources

- A. Chakrabarti and O. Regev, "An optimal lower bound on the communication complexity of Gap-Hamming-Distance", *SIAM Journal on Computing* 41(5):1299–1317, 2012, Proposition 4.4 with its proof, [https://doi.org/10.1137/120861072](https://doi.org/10.1137/120861072); read in arXiv:1009.3460, whose numbering is used here.
- A. A. Sherstov, "The communication complexity of Gap Hamming Distance", *Theory of Computing* 8(8):197–208, 2012, [https://doi.org/10.4086/toc.2012.v008a008](https://doi.org/10.4086/toc.2012.v008a008).
