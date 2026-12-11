# Ordinary equilibrium existence reduces to symmetric equilibrium existence

Given a symmetric game network with $n$ players, its representation and an initial configuration $t$, there is a polynomial-time construction of a symmetric network with the same $n$ players and a designated configuration $t'$ in which a symmetric pure Nash equilibrium exists exactly when an ordinary pure Nash equilibrium exists from $t$ in the original network. The observations in the target are specified by projection and a test of the player’s copy tag. The original objectives and payoffs are read on the projected plays.

## Proof sketch

Replace the local arena by $n$ tagged, disconnected copies and start player $i$ in copy $i$. A player observes its own copy tag and its original observation after the tags are erased. The objectives ignore tags. In the authors’ construction the original strategies can be used on their assigned copies and transported to the others; projecting a unilateral deviation gives a deviation with the same payoff. The reverse direction restricts a symmetric profile to the assigned copies.

## Depends on

- [Symmetric pure Nash equilibrium from a configuration](symmetric-equilibrium.md)
- [Polynomial-time many-one reducibility](../../../complexity-classes/polynomial-time-on-single-tape-machines/polytime-many-one.md)

## Proof depends on

None.

## Sources

- P. Bouyer, N. Markey and S. Vester, [“Nash equilibria in symmetric graph games with partial observation”](https://doi.org/10.1016/j.ic.2016.10.010), *Information and Computation* 254 (2017), 238–258, Proposition 18 and its proof (Lemmas 19–22).
- P. Bouyer, N. Markey and S. Vester, [“Nash Equilibria in Symmetric Games with Partial Observation”](https://doi.org/10.4204/EPTCS.146.7), *SR 2014*, EPTCS 146, 49–55, Proposition 10.
