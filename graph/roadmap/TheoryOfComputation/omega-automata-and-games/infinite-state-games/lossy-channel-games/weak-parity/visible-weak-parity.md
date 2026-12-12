# Winning a visible weak parity objective

Let $G$ be a lossy channel game under incomplete information. A visible priority function $r$ assigns to each state observation a priority in $\{0,\ldots,n\}$ for some $n\in\mathbb N$. A strategy for player $\exists$ is winning for the visible weak parity objective if every **infinite** play in its outcomes, with state sequence $s_0,s_1,\ldots$, satisfies

$$
\min_{i\geq 0} r(\operatorname{obs}(s_i))\ \text{is even}.
$$

The minimum ranges over all positions, including those at which process $1$ is selected. A priority seen just once counts. Finite outcomes impose no condition in this definition.

## Depends on

- [Lossy channel game structures with incomplete information](incomplete-information-game.md)
- [Observation-consistent strategies in a lossy channel game](observation-consistent-strategy.md)

## Proof depends on

None.

## Sources

- R. Dimitrova and B. Finkbeiner, [“Lossy Channel Games under Incomplete Information”](https://eprints.whiterose.ac.uk/id/eprint/156438/7/sr13.pdf), *EPTCS* 112 (2013), §3, p. 50, definition immediately before Proposition 3.
