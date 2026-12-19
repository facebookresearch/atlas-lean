# Reduction lemma for collapsing distributions

For a function built coordinatewise from a primitive and a collapsing input distribution, the information a protocol reveals about one coordinate is at least the conditional information complexity of the primitive.

Notation is as on the pages on [conditional information complexity](information-cost-and-conditional-information-complexity.md) and on [decomposable functions and collapsing distributions](decomposable-functions-and-collapsing-distributions.md). Let $L \subseteq \mathcal X \times \mathcal Y$.

**Theorem (Bar-Yossef, Jayram, Kumar and Sivakumar).** Let $\Pi$ be a $\delta$-error protocol for a function $f : L^n \to \{0, 1\}$ that is decomposable with primitive $h$. Let $\zeta$ be a mixture of product distributions on $L \times \mathcal D$, let $\eta = \zeta^n$, and let $((\mathbf X, \mathbf Y), \mathbf D) \sim \eta$. If the distribution of $(\mathbf X, \mathbf Y)$ is collapsing for $f$, then for every $j \in [n]$,

$$
I(X_j, Y_j; \Pi(\mathbf X, \mathbf Y) \mid \mathbf D) \ge \mathrm{CIC}_{\zeta, \delta}(h) .
$$

## Depends on

- [Conditional information cost and conditional information complexity](information-cost-and-conditional-information-complexity.md)
- [Decomposable functions and collapsing distributions](decomposable-functions-and-collapsing-distributions.md)

## Sources

- Z. Bar-Yossef, T. S. Jayram, R. Kumar, and D. Sivakumar, "An information statistics approach to data stream and communication complexity", *Journal of Computer and System Sciences* 68(4):702–732, 2004, [https://doi.org/10.1016/j.jcss.2003.11.006](https://doi.org/10.1016/j.jcss.2003.11.006): Section 5, Lemma 5.5 with its proof.
