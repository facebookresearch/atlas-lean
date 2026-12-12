# Yao's corruption bound

If under some distribution every rectangle of nontrivial measure is corrupted by a constant fraction of inputs with the other answer, then every randomized protocol for the function needs many bits.

Let $X$ and $Y$ be finite sets and $f$ a partial Boolean function on $X \times Y$ with values $\pm 1$ on its domain. A *rectangle* of $X \times Y$ is a set $A \times B$ with $A \subseteq X$ and $B \subseteq Y$. For $\xi \in (0, 1)$ let $R_\xi(f)$ be the [randomized communication complexity of $f$ with error $\xi$](../streaming-sketching-and-sublinear-complexity/promise-rand-complexity.md), the least cost of a randomized protocol that outputs $f(x, y)$ with probability at least $1 - \xi$ on every input $(x, y)$ in the domain of $f$.

**Theorem.** Let $\varepsilon, \delta \in (0, 1)$, and suppose that there is a probability distribution $\mu$ on $X \times Y$ such that

$$
\mu\big(R \cap f^{-1}(+1)\big) > \varepsilon\, \mu\big(R \cap f^{-1}(-1)\big)
$$

for every rectangle $R \subseteq X \times Y$ with $\mu(R) > \delta$. Then, for every $\xi \in (0, 1)$,

$$
2^{R_\xi(f)} \ge \frac{1}{\delta}\Big(\mu\big(f^{-1}(-1)\big) - \frac{\xi}{\varepsilon}\Big).
$$

## Depends on

- [Randomized communication complexity of a promise problem](../streaming-sketching-and-sublinear-complexity/promise-rand-complexity.md)

## Proof depends on

- [Yao's minimax principle for communication complexity](rand-complexity-eq-i-sup-dist-complexity.md)

## Sources

- A. A. Sherstov, "The communication complexity of Gap Hamming Distance", *Theory of Computing* 8(8):197–208, 2012, [https://doi.org/10.4086/toc.2012.v008a008](https://doi.org/10.4086/toc.2012.v008a008): Section 2, Theorem 2.3 (after Yao, and Babai, Frankl and Simon), with the informal proof in Section 1.1.
