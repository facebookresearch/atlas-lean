# A symmetric strategy profile is determined by one player’s policy

Fix a symmetric representation $\pi$ of a game network with at least one player. Let $f$ be a legal pure strategy for player $0$ that agrees on histories indistinguishable to that player. Setting

$$
\sigma_i(h)=f\bigl(h(\pi_{i,0}^{-1})\bigr)
$$

for every player $i$ and history $h$ gives a realizable symmetric profile. Conversely, a symmetric profile has this form with $f=\sigma_0$.

## Proof sketch

Bouyer, Markey and Vester use the composition law for the permutations to check symmetry. Transport to player $0$ takes indistinguishable histories to indistinguishable histories, so $f$ also gives a realizable strategy in each role.

## Depends on

- [Realizable symmetric strategy profiles](symmetric-profile.md)

## Proof depends on

None.

## Sources

- P. Bouyer, N. Markey and S. Vester, [“Nash equilibria in symmetric graph games with partial observation”](https://doi.org/10.1016/j.ic.2016.10.010), *Information and Computation* 254 (2017), 238–258, Lemma 15, and §4.3 on reconstruction of a memoryless profile.
- P. Bouyer, N. Markey and S. Vester, [“Nash Equilibria in Symmetric Games with Partial Observation”](https://doi.org/10.4204/EPTCS.146.7), *SR 2014*, EPTCS 146, 49–55, Lemma 8.
