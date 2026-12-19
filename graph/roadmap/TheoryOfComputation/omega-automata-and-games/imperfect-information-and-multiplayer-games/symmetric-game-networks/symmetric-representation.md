# Symmetric representations of a game network

For a permutation $\pi$ of the $n$ players, write $t(\pi)_h=t_{\pi(h)}$ for its action on a configuration, and apply it pointwise to a history or play. A symmetric representation assigns to each ordered pair $i,j$ a permutation $\pi_{i,j}$ taking $i$ to $j$. For all players $i,j,k$ it satisfies $\pi_{i,i}=\mathrm{id}$ and $\pi_{k,j}\circ\pi_{i,k}=\pi_{i,j}$.

The representation must carry both observations and objectives between roles. For all configurations $t,u$ and every play $\rho$,

$$
t\equiv_i u\quad\Longleftrightarrow\quad t(\pi_{i,j}^{-1})\equiv_j u(\pi_{i,j}^{-1}),
\qquad
\rho\in\Omega_i\quad\Longleftrightarrow\quad \rho(\pi_{i,j}^{-1})\in\Omega_j.
$$

A game network is symmetric if it has such a representation. The representation is part of the input when testing a profile for symmetry.

## Depends on

- [Game networks with partial observation](game-network.md)

## Proof depends on

None.

## Sources

- P. Bouyer, N. Markey and S. Vester, [“Nash equilibria in symmetric graph games with partial observation”](https://doi.org/10.1016/j.ic.2016.10.010), *Information and Computation* 254 (2017), 238–258, Definition 8 and the convention at the end of §2.2.
- P. Bouyer, N. Markey and S. Vester, [“Nash Equilibria in Symmetric Games with Partial Observation”](https://doi.org/10.4204/EPTCS.146.7), *SR 2014*, EPTCS 146, 49–55, Definition 7.
