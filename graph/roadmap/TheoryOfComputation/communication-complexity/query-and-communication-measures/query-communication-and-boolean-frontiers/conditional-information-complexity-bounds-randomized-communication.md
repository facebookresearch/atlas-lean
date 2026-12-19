# Conditional information complexity bounds randomized communication

The cost of a randomized protocol is at least its conditional information cost under every mixture of product distributions, so randomized communication complexity is at least conditional information complexity.

Notation is as on the pages on [private-coin randomized protocols](private-coin-randomized-protocols.md), [information complexity](information-cost-and-information-complexity.md) and [conditional information complexity](information-cost-and-conditional-information-complexity.md).

**Theorem (Bar-Yossef, Jayram, Kumar and Sivakumar).** Let $f : L \to \{0, 1\}$ with $L \subseteq \mathcal X \times \mathcal Y$, let $\eta$ be a mixture of product distributions on $L \times \mathcal T$, and let $((X, Y), T) \sim \eta$. For every $\delta$-error protocol $\Pi$ for $f$,

$$
|\Pi| \ge I(X, Y; \Pi(X, Y)) \ge I(X, Y; \Pi(X, Y) \mid T) ,
$$

and hence $R^{\mathrm{priv}}_\delta(f) \ge \mathrm{IC}_{\mu, \delta}(f) \ge \mathrm{CIC}_{\eta, \delta}(f)$, where $\mu$ is the marginal of $\eta$ on $L$.

## Depends on

- [Private-coin randomized protocols and their communication complexity](private-coin-randomized-protocols.md)
- [Information cost and information complexity](information-cost-and-information-complexity.md)
- [Conditional information cost and conditional information complexity](information-cost-and-conditional-information-complexity.md)

## Sources

- Z. Bar-Yossef, T. S. Jayram, R. Kumar, and D. Sivakumar, "An information statistics approach to data stream and communication complexity", *Journal of Computer and System Sciences* 68(4):702–732, 2004, [https://doi.org/10.1016/j.jcss.2003.11.006](https://doi.org/10.1016/j.jcss.2003.11.006): Section 4, Proposition 4.3, Proposition 4.6 and Corollary 4.7, with their proofs.
