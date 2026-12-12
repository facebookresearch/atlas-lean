# Gap-Hamming distance at gap √n needs linear randomized communication

Telling pairs of sign vectors with inner product at most $-\sqrt n$ from those with inner product at least $\sqrt n$ needs $\Omega(n)$ bits of randomized communication.

On $\{-1, +1\}^n \times \{-1, +1\}^n$ let

$$
\mathrm{GHD}_n(x, y) = \begin{cases} -1 & \text{if } \langle x, y \rangle \le -\sqrt n, \\ +1 & \text{if } \langle x, y \rangle \ge \sqrt n, \end{cases}
$$

undefined otherwise. With $x_i = (-1)^{a_i}$ and $y_i = (-1)^{b_i}$ for bit strings $a, b$, one has $\langle x, y \rangle = n - 2\Delta(a, b)$, so $\mathrm{GHD}_n$ is the [Gap-Hamming Distance promise problem](gap-hamming-distance-problem.md) with gap $\sqrt n / 2$, with the answers renamed.

**Theorem (Chakrabarti and Regev; Sherstov).** There are $c > 0$ and $n_0$ such that, for every $n \ge n_0$, the [randomized communication complexity](promise-rand-complexity.md) of $\mathrm{GHD}_n$ with error $1/3$ is at least $cn$.

## Depends on

- [Gap-Hamming Distance promise problem](gap-hamming-distance-problem.md)
- [Randomized communication complexity of a promise problem](promise-rand-complexity.md)

## Proof depends on

- [Gap orthogonality needs linear randomized communication](gap-orthogonality-needs-linear-communication.md)

## Sources

- A. A. Sherstov, "The communication complexity of Gap Hamming Distance", *Theory of Computing* 8(8):197–208, 2012, [https://doi.org/10.4086/toc.2012.v008a008](https://doi.org/10.4086/toc.2012.v008a008): Section 1, definition (1.1) and Theorem 1.1 (Chakrabarti and Regev), and Section 4, Corollary, by the reduction of Figure 1.
- A. Chakrabarti and O. Regev, "An optimal lower bound on the communication complexity of Gap-Hamming-Distance", *SIAM Journal on Computing* 41(5):1299–1317, 2012, [https://doi.org/10.1137/120861072](https://doi.org/10.1137/120861072); read in arXiv:1009.3460, whose numbering is used here: Section 2.4, Theorem 2.6.
