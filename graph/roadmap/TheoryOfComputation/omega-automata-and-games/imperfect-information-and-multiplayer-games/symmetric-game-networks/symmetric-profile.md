# Realizable symmetric strategy profiles

In a game network with a fixed symmetric representation $\pi$, a pure strategy $\sigma_i$ chooses at every history a legal action for player $i$ at its last local state and is **realizable** if it chooses the same action at histories indistinguishable to $i$. A profile $\sigma$ of realizable strategies is symmetric if, for all players $i,j$ and every history $h$,

$$
\sigma_i(h)=\sigma_j\bigl(h(\pi_{i,j}^{-1})\bigr).
$$

## Depends on

- [Symmetric representations of a game network](symmetric-representation.md)

## Proof depends on

None.

## Sources

- P. Bouyer, N. Markey and S. Vester, [“Nash equilibria in symmetric graph games with partial observation”](https://doi.org/10.1016/j.ic.2016.10.010), *Information and Computation* 254 (2017), 238–258, §§2.1–2.2, especially the definitions following Definitions 6 and 8.
- P. Bouyer, N. Markey and S. Vester, [“Nash Equilibria in Symmetric Games with Partial Observation”](https://doi.org/10.4204/EPTCS.146.7), *SR 2014*, EPTCS 146, 49–55, §2.1, definitions following Definitions 4 and 7.
