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
- [Rectangles of almost orthogonal pairs are exponentially small](almost-orthogonal-rectangles-are-exponentially-small.md)

## Proof sketch

Sherstov applies the corruption bound, with $\mu$ the uniform distribution, to the partial function $f_n$ on $\{-1, +1\}^n \times \{-1, +1\}^n$ that is $-1$ when $|\langle x, y \rangle| \le \sqrt n / 8$ and $+1$ when $|\langle x, y \rangle| \ge \sqrt n / 4$. By the theorem on [rectangles of almost orthogonal pairs](almost-orthogonal-rectangles-are-exponentially-small.md), $\mu(R \cap f_n^{-1}(+1)) > \varepsilon\, \mu(R)$ for every rectangle $R$ with $\mu(R) > 2^{-\varepsilon n}$, and $\mu(f_n^{-1}(-1)) = \Theta(1)$, so $f_n$ needs $\Omega(n)$ bits. Finally $f_n(x, y) = \mathrm{ORT}_{64n}(x^{64}, y^{64})$, where $x^{64}$ is $x$ repeated $64$ times (Section 4, proof of the Main Theorem).

## Sources

- A. A. Sherstov, "The communication complexity of Gap Hamming Distance", *Theory of Computing* 8(8):197–208, 2012, [https://doi.org/10.4086/toc.2012.v008a008](https://doi.org/10.4086/toc.2012.v008a008): Section 1.3, definition (1.3), and Section 4, Main Theorem.
