# Information cost and information complexity

The information cost of a randomized protocol under an input distribution is the mutual information between the inputs and the transcript, and the information complexity of a function is the infimum of the information costs of its $\delta$-error protocols.

Protocols, $\delta$-error protocols and transcripts are as on the page on [private-coin randomized protocols](private-coin-randomized-protocols.md). For random variables with finitely many values, $I(\,\cdot\,; \cdot)$ is the [mutual information of their finite joint law](../../../../InformationTheory/entropy-and-mutual-information/conditional-mutual-information/finite-mutual-information.md), in bits. Let $L \subseteq \mathcal X \times \mathcal Y$, $f : L \to \{0, 1\}$, $\mu$ a distribution on $L$ and $(X, Y) \sim \mu$.

- The *information cost* of a protocol $\Pi$ with respect to $\mu$ is $I(X, Y; \Pi(X, Y))$, where the coins of $\Pi$ are independent of $(X, Y)$.
- The *$\delta$-error information complexity* $\mathrm{IC}_{\mu, \delta}(f)$ is the infimum of the information costs of $\delta$-error protocols for $f$ with respect to $\mu$. The source writes "minimum"; since protocols of every length are allowed, the infimum is the precise reading.

## Depends on

- [Private-coin randomized protocols and their communication complexity](private-coin-randomized-protocols.md)
- [Mutual information of a finite joint law](../../../../InformationTheory/entropy-and-mutual-information/conditional-mutual-information/finite-mutual-information.md)

## Sources

- Z. Bar-Yossef, T. S. Jayram, R. Kumar, and D. Sivakumar, "An information statistics approach to data stream and communication complexity", *Journal of Computer and System Sciences* 68(4):702–732, 2004, [https://doi.org/10.1016/j.jcss.2003.11.006](https://doi.org/10.1016/j.jcss.2003.11.006): Section 2 (the information-theoretic notation) and Section 4, Definitions 4.1 and 4.2.
