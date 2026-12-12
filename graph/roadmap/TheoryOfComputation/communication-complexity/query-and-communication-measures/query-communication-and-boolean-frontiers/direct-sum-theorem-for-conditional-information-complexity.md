# Direct sum theorem for conditional information complexity

The conditional information complexity of a decomposable function under a collapsing product distribution is at least $n$ times that of its primitive.

Notation is as on the pages on [conditional information complexity](information-cost-and-conditional-information-complexity.md) and on the [reduction lemma](reduction-lemma-for-collapsing-distributions.md), which defines decomposable functions and collapsing distributions.

**Theorem (Bar-Yossef, Jayram, Kumar and Sivakumar).** Let $f : L^n \to \{0, 1\}$ be decomposable with primitive $h$. Let $\zeta$ be a mixture of product distributions on $L \times \mathcal D$, let $\eta = \zeta^n$, and let $((\mathbf X, \mathbf Y), \mathbf D) \sim \eta$. If the distribution of $(\mathbf X, \mathbf Y)$ is collapsing for $f$, then

$$
\mathrm{CIC}_{\eta, \delta}(f) \ge n \cdot \mathrm{CIC}_{\zeta, \delta}(h) .
$$

The proof gives more: every $\delta$-error protocol $\Pi$ for $f$ satisfies $I(\mathbf X, \mathbf Y; \Pi(\mathbf X, \mathbf Y) \mid \mathbf D) \ge n \cdot \mathrm{CIC}_{\zeta, \delta}(h)$.

## Depends on

- [Information cost and conditional information complexity](information-cost-and-conditional-information-complexity.md)
- [Reduction lemma for collapsing distributions](reduction-lemma-for-collapsing-distributions.md)

## Proof depends on

- [Information cost decomposition lemma](information-cost-decomposition-lemma.md)
- [Reduction lemma for collapsing distributions](reduction-lemma-for-collapsing-distributions.md)

## Sources

- Z. Bar-Yossef, T. S. Jayram, R. Kumar, and D. Sivakumar, "An information statistics approach to data stream and communication complexity", *Journal of Computer and System Sciences* 68(4):702–732, 2004, [https://doi.org/10.1016/j.jcss.2003.11.006](https://doi.org/10.1016/j.jcss.2003.11.006): Section 5, Theorem 5.6 with its proof.
