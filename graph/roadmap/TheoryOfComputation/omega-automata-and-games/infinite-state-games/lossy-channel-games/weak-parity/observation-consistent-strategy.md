# Observation-consistent strategies in a lossy channel game

A strategy for player $\exists$ is a total function on finite play prefixes ending at a state where process $0$ is selected. It returns a legal proposal for that state. Its outcomes are all plays whose proposals at process-$0$ states agree with the strategy at the respective prefixes.

For such a prefix $\rho$, form the observation history $\operatorname{obs}^+(\rho)$ by keeping, in their original order, the state observations at process-$0$ states and the **executed** labels in $\Sigma_0$. Discard process-$1$ states, labels in $\Sigma_1$, and the proposals themselves. A strategy $f$ is *observation-consistent* if for every two prefixes in its domain,

$$
\operatorname{obs}^+(\rho)=\operatorname{obs}^+(\rho')\quad\Longrightarrow\quad f(\rho)=f(\rho').
$$

## Depends on

- [Lossy channel game structures with incomplete information](incomplete-information-game.md)
- [Plays in a lossy channel game under incomplete information](game-play.md)

## Proof depends on

None.

## Sources

- R. Dimitrova and B. Finkbeiner, [“Lossy Channel Games under Incomplete Information”](https://eprints.whiterose.ac.uk/id/eprint/156438/7/sr13.pdf), *EPTCS* 112 (2013), §2, p. 46, strategies, outcomes, and $\operatorname{obs}^+$-consistency.
