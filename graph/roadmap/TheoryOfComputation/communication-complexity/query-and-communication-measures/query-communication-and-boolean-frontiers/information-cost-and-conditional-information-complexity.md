# Conditional information cost and conditional information complexity

Conditioning the information cost of a protocol on an auxiliary variable that makes the two inputs independent gives its conditional information cost, and the infimum over $\delta$-error protocols is the conditional information complexity.

Protocols, $\delta$-error protocols and transcripts are as on the page on [private-coin randomized protocols](private-coin-randomized-protocols.md). For random variables with finitely many values, $I(\,\cdot\,; \cdot \mid \cdot)$ is the [conditional mutual information of their finite joint law](../../../../InformationTheory/entropy-and-mutual-information/conditional-mutual-information/finite-conditional-mutual-information.md), in bits.

Let $L \subseteq \mathcal X \times \mathcal Y$, $f : L \to \{0, 1\}$, and $(X, Y)$ a pair with values in $L$. Let $T$ be a random variable with values in a finite set $\mathcal T$, and let $\eta$ be the joint distribution of $((X, Y), T)$ on $L \times \mathcal T$. Then $\eta$ is a *mixture of product distributions* if $X$ and $Y$ are independent conditioned on $T$.

- The *conditional information cost* of $\Pi$ with respect to such an $\eta$ is $I(X, Y; \Pi(X, Y) \mid T)$, where the coins of $\Pi$ are independent of $((X, Y), T)$.
- The *$\delta$-error conditional information complexity* $\mathrm{CIC}_{\eta, \delta}(f)$ is the infimum of the conditional information costs of $\delta$-error protocols for $f$ with respect to $\eta$. The source writes "minimum"; since protocols of every length are allowed, the infimum is the precise reading.

## Depends on

- [Private-coin randomized protocols and their communication complexity](private-coin-randomized-protocols.md)
- [Conditional mutual information of a finite joint law](../../../../InformationTheory/entropy-and-mutual-information/conditional-mutual-information/finite-conditional-mutual-information.md)

## Sources

- Z. Bar-Yossef, T. S. Jayram, R. Kumar, and D. Sivakumar, "An information statistics approach to data stream and communication complexity", *Journal of Computer and System Sciences* 68(4):702–732, 2004, [https://doi.org/10.1016/j.jcss.2003.11.006](https://doi.org/10.1016/j.jcss.2003.11.006): Section 4, Definitions 4.4 and 4.5.
