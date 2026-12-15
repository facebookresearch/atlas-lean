# Yao's corruption bound

Under the rectangle corruption hypothesis below, if $\mu(f^{-1}(-1))-\xi/\varepsilon$ is bounded below by a positive constant, the communication cost is at least $\log_2(1/\delta)-O(1)$.

Let $X$ and $Y$ be finite sets and $f$ a partial Boolean function on $X \times Y$ with values $\pm 1$ on its domain. A *rectangle* of $X \times Y$ is a set $A \times B$ with $A \subseteq X$ and $B \subseteq Y$. For $\xi \in (0, 1)$ let $R_\xi(f)$ be the [randomized communication complexity of $f$ with error $\xi$](../../streaming-sketching-and-sublinear-complexity/promise-rand-complexity.md), the least cost of a randomized protocol that outputs $f(x, y)$ with probability at least $1 - \xi$ on every input $(x, y)$ in the domain of $f$.

**Theorem.** Let $\varepsilon, \delta \in (0, 1)$, and suppose that there is a probability distribution $\mu$ on $X \times Y$ such that

$$
\mu\big(R \cap f^{-1}(+1)\big) > \varepsilon\, \mu\big(R \cap f^{-1}(-1)\big)
$$

for every rectangle $R \subseteq X \times Y$ with $\mu(R) > \delta$. Then, for every $\xi \in (0, 1)$,

$$
2^{R_\xi(f)} \ge \frac{1}{\delta}\Big(\mu\big(f^{-1}(-1)\big) - \frac{\xi}{\varepsilon}\Big).
$$

## Depends on

- [Randomized communication complexity of a promise problem](../../streaming-sketching-and-sublinear-complexity/promise-rand-complexity.md)

## Proof depends on

- [Rectangle lemma](../../rectangles-rank-and-deterministic-protocols/deterministic-communication-protocols/transcript-eq-iff.md)
- [A protocol of depth $d$ has at most $2^d$ leaves](../../rectangles-rank-and-deterministic-protocols/deterministic-communication-protocols/card-leaves-le.md)

## Proof sketch

A randomized protocol of cost $c$ that errs with probability at most $\xi$ on every input in the domain of $f$ is a probability distribution over deterministic protocols of cost at most $c$, so some deterministic protocol in its support errs on a set of $\mu$-measure at most $\xi$ within the domain of $f$. Its at most $2^c$ leaves partition $X \times Y$ into rectangles on which its output is constant. The corruption inequality on the rectangles with output $-1$ and measure above $\delta$, together with the at most $2^c \delta$ measure of the others, bounds $\mu(f^{-1}(-1))$ by $\xi / \varepsilon + 2^c \delta$ (Section 1.1, which also notes that the argument applies unchanged to partial functions).

## Sources

- A. A. Sherstov, "The communication complexity of Gap Hamming Distance", *Theory of Computing* 8(8):197–208, 2012, [https://doi.org/10.4086/toc.2012.v008a008](https://doi.org/10.4086/toc.2012.v008a008): Section 2, Theorem 2.3 (after Yao, and Babai, Frankl and Simon), with the informal proof in Section 1.1.
