# Information cost decomposition lemma

Under a product of mixtures of product distributions, the conditional information cost of a protocol is at least the sum over coordinates of the information its transcript reveals about each coordinate.

Notation is as on the page on [conditional information complexity](information-cost-and-conditional-information-complexity.md).

**Theorem (Bar-Yossef, Jayram, Kumar and Sivakumar).** Let $\Pi$ be a randomized protocol whose inputs lie in $L^n$, for some $L \subseteq \mathcal X \times \mathcal Y$. Let $\zeta$ be a mixture of product distributions on $L \times \mathcal D$, let $\eta = \zeta^n$, and let $((\mathbf X, \mathbf Y), \mathbf D) \sim \eta$, so that the triples $(X_j, Y_j, D_j)$, $j \in [n]$, are independent with law $\zeta$. Then

$$
I(\mathbf X, \mathbf Y; \Pi(\mathbf X, \mathbf Y) \mid \mathbf D) \ge \sum_{j=1}^n I(X_j, Y_j; \Pi(\mathbf X, \mathbf Y) \mid \mathbf D) .
$$

## Depends on

- [Conditional information cost and conditional information complexity](information-cost-and-conditional-information-complexity.md)

## Proof depends on

- [Chain rule for mutual information](../../../../InformationTheory/entropy-and-mutual-information/conditional-mutual-information/finite-mutual-information-chain-rule.md)

## Sources

- Z. Bar-Yossef, T. S. Jayram, R. Kumar, and D. Sivakumar, "An information statistics approach to data stream and communication complexity", *Journal of Computer and System Sciences* 68(4):702–732, 2004, [https://doi.org/10.1016/j.jcss.2003.11.006](https://doi.org/10.1016/j.jcss.2003.11.006): Section 5, Lemma 5.1 with its proof.
