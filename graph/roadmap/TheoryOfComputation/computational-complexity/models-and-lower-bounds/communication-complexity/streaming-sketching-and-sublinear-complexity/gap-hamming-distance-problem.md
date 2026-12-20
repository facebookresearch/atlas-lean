# Gap-Hamming Distance promise problem

The Gap-Hamming Distance promise problem $\mathrm{GHD}_{n, g}$ asks Alice and Bob, given $x, y \in \{0,1\}^n$, to distinguish $\Delta(x, y) \ge n/2 + g$ from $\Delta(x, y) \le n/2 - g$.

## Definition

Let $n \ge 0$ be an integer and let $g > 0$ be a real gap parameter. For $x, y \in \{0,1\}^n$, let $\Delta(x, y) = |\{i \in \{1, \dots, n\} : x_i \ne y_i\}|$ denote their Hamming distance. The *Gap-Hamming Distance promise problem* $\mathrm{GHD}_{n, g}$ is the partial Boolean function defined on the promise domain $\mathcal{D}_{n, g}$ of pairs $(x, y) \in \{0,1\}^n \times \{0,1\}^n$ satisfying $|\Delta(x, y) - n/2| \ge g$ by

$$
\mathrm{GHD}_{n, g}(x, y) = \begin{cases} 1 & \text{if } \Delta(x, y) \ge n/2 + g, \\ 0 & \text{if } \Delta(x, y) \le n/2 - g. \end{cases}
$$

## Expansion

Statement prerequisites:

- [Public-coin randomized protocol](../randomized-and-distributional-communication/randomized-communication-protocols/public-coin-protocol.md)
- [Randomized communication complexity](../randomized-and-distributional-communication/randomized-communication-protocols/rand-complexity.md)

Proof prerequisites:

- [Public-coin randomized protocol](../randomized-and-distributional-communication/randomized-communication-protocols/public-coin-protocol.md)
- [Randomized communication complexity](../randomized-and-distributional-communication/randomized-communication-protocols/rand-complexity.md)

## Sources

- P. Indyk and D. Woodruff, "Tight lower bounds for the distinct elements problem", *Proceedings of the 44th Annual IEEE Symposium on Foundations of Computer Science (FOCS)*, pp. 283–288, 2003, [https://doi.org/10.1109/SFCS.2003.1238202](https://doi.org/10.1109/SFCS.2003.1238202).
- A. Chakrabarti and O. Regev, "An optimal lower bound on the communication complexity of Gap-Hamming-Distance", *SIAM Journal on Computing* 41(5):1299–1317, 2012, [https://doi.org/10.1137/120861072](https://doi.org/10.1137/120861072).
