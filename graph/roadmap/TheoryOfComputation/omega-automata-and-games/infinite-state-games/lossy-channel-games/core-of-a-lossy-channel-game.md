# The core of a concurrent stochastic lossy channel game

A game $G$ gives each player $i$ in a concurrent stochastic lossy channel arena an objective $\Phi_i$. A player wins under a strategy profile $\sigma$ if $\Phi_i$ holds under $\sigma$ from the initial state (the initial location with the channel empty), and loses otherwise.

A **beneficial coalitional deviation** from $\sigma$ consists of a nonempty set $C$ of players and one strategy $\tau_i$ for each $i\in C$. Every member must lose under $\sigma$. The coalition must also be able to make every member win: for **every** strategy profile $\rho$ of the players outside $C$, every $i\in C$ wins under the combined profile $(\tau_C,\rho)$. The outsiders are not required to keep their strategies from $\sigma$.

The **core** of $G$, denoted $\operatorname{Core}(G)$, is the set of strategy profiles from which there is no beneficial coalitional deviation.

## Depends on

- [Path measure of a strategy profile in a lossy channel arena](strategy-profile-path-measure.md)

## Proof depends on

None.

## Sources

- D. Stan, M. Najib, A. W. Lin and P. A. Abdulla, [*Concurrent Stochastic Lossy Channel Games*](https://doi.org/10.4230/LIPIcs.CSL.2024.46), CSL 2024, §3.5, Definitions 11–12, and §4, Definition 13 and the following paragraph.
