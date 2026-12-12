# Gap orthogonality needs linear randomized communication

Telling nearly orthogonal pairs of sign vectors from pairs far from orthogonal needs $\Omega(n)$ bits of randomized communication.

*Gap orthogonality* is the partial Boolean function on $\{-1, +1\}^n \times \{-1, +1\}^n$ with

$$
\mathrm{ORT}_n(x, y) = \begin{cases} -1 & \text{if } |\langle x, y \rangle| \le \sqrt n, \\ +1 & \text{if } |\langle x, y \rangle| \ge 2\sqrt n, \end{cases}
$$

undefined otherwise, where $\langle x, y \rangle = \sum_i x_i y_i$.

**Theorem (Sherstov).** There are $c > 0$ and $n_0$ such that, for every $n \ge n_0$, the [randomized communication complexity](promise-rand-complexity.md) of $\mathrm{ORT}_n$ with error $1/3$ is at least $cn$.

## Depends on

- [Randomized communication complexity of a promise problem](promise-rand-complexity.md)

## Proof depends on

- [Yao's corruption bound](../randomized-communication-protocols/yao-s-corruption-bound.md)
- [Large rectangles are corrupted for gap orthogonality](large-rectangles-are-corrupted-for-gap-orthogonality.md)

## Sources

- A. A. Sherstov, "The communication complexity of Gap Hamming Distance", *Theory of Computing* 8(8):197–208, 2012, [https://doi.org/10.4086/toc.2012.v008a008](https://doi.org/10.4086/toc.2012.v008a008): Section 1.3, definition (1.3), and Section 4, Main Theorem.
