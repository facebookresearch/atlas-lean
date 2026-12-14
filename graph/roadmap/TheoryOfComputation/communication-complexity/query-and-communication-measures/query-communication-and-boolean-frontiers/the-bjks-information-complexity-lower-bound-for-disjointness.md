# BJKS information-complexity direct-sum lower bound for disjointness

Under the product-conditioned collapsing distribution for $\mathrm{DISJ}_n$, the conditional information cost of every $\delta$-error protocol decomposes additively across $n$ coordinates, yielding $I(X, Y; \Pi(X, Y) \mid D) = \Omega(n)$.

## Statement

Let $n \ge 1$ and $0 \le \delta < 1/4$, and let $\mathrm{DISJ}_n$ be the [set intersection function](../../randomized-communication-protocols/disj-fn.md) (written $\mathrm{DIS}_n$ on that page) on $\{0,1\}^n \times \{0,1\}^n$, which is $1$ exactly when some coordinate has $x_i = y_i = 1$. Let $\zeta$ be the following distribution of $((X, Y), D)$ on $\{0,1\}^2 \times \{a, b\}$: $D$ is uniform on $\{a, b\}$; if $D = a$, then $X = 0$ and $Y$ is uniform on $\{0,1\}$; if $D = b$, then $Y = 0$ and $X$ is uniform on $\{0,1\}$. It is a mixture of product distributions, and $\zeta^n$ is the distribution of $((\mathbf X, \mathbf Y), \mathbf D)$ with independent coordinates. Then for every $\delta$-error randomized protocol $\Pi$ for $\mathrm{DISJ}_n$, in the sense of the page on [private-coin randomized protocols](private-coin-randomized-protocols.md), with $\mathrm{CIC}$ as on the page on [conditional information complexity](information-cost-and-conditional-information-complexity.md),

$$
|\Pi| \ge I\bigl(\mathbf X, \mathbf Y;\ \Pi(\mathbf X, \mathbf Y) \mid \mathbf D\bigr) \ge n \cdot \mathrm{CIC}_{\zeta, \delta}(\mathrm{AND}) \ge \frac{n}{4}\bigl(1 - 2\sqrt{\delta}\bigr),
$$

where $\mathrm{AND}$ is the and of two bits. Taking the minimum over $\Pi$ gives $R^{\mathrm{priv}}_\delta(\mathrm{DISJ}_n) \ge \frac n4 (1 - 2\sqrt\delta)$.

## Depends on

- [Set intersection function](../../randomized-communication-protocols/disj-fn.md)
- [Private-coin randomized protocols and their communication complexity](private-coin-randomized-protocols.md)
- [Conditional information cost and conditional information complexity](information-cost-and-conditional-information-complexity.md)

## Proof depends on

- [Conditional information complexity bounds randomized communication](conditional-information-complexity-bounds-randomized-communication.md)
- [Direct sum theorem for conditional information complexity](direct-sum-theorem-for-conditional-information-complexity.md)
- [Mutual information with a uniform choice bounds Hellinger distance](../../../../InformationTheory/entropy-and-mutual-information/jensen-shannon-divergence/mutual-information-with-a-uniform-choice-bounds-hellinger-distance.md)
- [Cut-and-paste lemma for randomized protocols](cut-and-paste-lemma-for-randomized-protocols.md)
- [Transcripts on inputs with different answers are far apart](transcripts-on-inputs-with-different-answers-are-far-apart.md)
- [The Hellinger distance satisfies the triangle inequality](../../../../Probability/convergence-of-measures/hellinger-distance/the-hellinger-distance-satisfies-the-triangle-inequality.md)

## Background

- [Randomized communication complexity of disjointness](../../randomized-communication-protocols/rand-complexity-disj-fn-ge.md): Kalyanasundaram–Schnitger / Razborov linear lower bound $R_\varepsilon(\mathrm{DISJ}_n) = \Omega(n)$.

## Sources

- Z. Bar-Yossef, T. S. Jayram, R. Kumar, and D. Sivakumar, "An information statistics approach to data stream and communication complexity", *Journal of Computer and System Sciences* 68(4):702–732, 2004, [https://doi.org/10.1016/j.jcss.2003.11.006](https://doi.org/10.1016/j.jcss.2003.11.006): Sections 4–6; Theorem 6.6, with the argument of Section 6 before it (equation (1), Lemmas 6.2, 6.3 and 6.5) and the direct sum of Section 5 (Corollary 5.7).
