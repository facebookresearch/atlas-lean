# The largest Hardy probability for two qubits is (5√5 − 11)/2

Over pure two-qubit states and projective measurements, the Hardy probability compatible with Hardy's conditions is at most $(5\sqrt 5 - 11)/2 \approx 0.0902$, and this value is attained.

Use the terms of [Hardy's conditions and the Hardy probability](hardy-conditions.md) with $H_A = H_B = \mathbb{C}^2$. Let $\varphi = (1 + \sqrt 5)/2$, so that $\varphi^{-5} = (5\sqrt 5 - 11)/2$.

1. For every unit vector $\psi \in \mathbb{C}^2 \otimes \mathbb{C}^2$ and all projective measurements $\{E^x_0, E^x_1\}$ and $\{F^y_0, F^y_1\}$ ($x, y \in \{0, 1\}$) on $\mathbb{C}^2$ whose behaviour $P(a, b \mid x, y) = \langle \psi, (E^x_a \otimes F^y_b)\psi \rangle$ satisfies Hardy's conditions, the Hardy probability satisfies $P(1, 1 \mid 0, 0) \le (5\sqrt 5 - 11)/2$.
2. There are a unit vector $\psi$ and projective measurements in which all eight projections have rank one, whose behaviour satisfies Hardy's conditions and has Hardy probability exactly $(5\sqrt 5 - 11)/2$.

Mixed states and general measurements, in every finite dimension, are the subject of [the device-independent bound on the Hardy probability](hardy-probability-bound-in-finite-dimensions.md).

## Depends on

- [Hardy's conditions and the Hardy probability](hardy-conditions.md)

## Proof depends on

- [The Hardy probability vanishes when one projection is 0 or the identity](hardy-probability-with-a-trivial-projection.md), for the case in which one of the projections has rank $0$ or $2$
- [The Hardy probability of rank-one measurements on two qubits](hardy-probability-of-rank-one-measurements.md)
- [The maximum of the two-qubit Hardy function on the simplex](maximum-of-the-two-qubit-hardy-function.md)

## Expansion

The three steps of the proof have pages, listed above. It remains to find the locator of the statement in the 1993 paper of Hardy cited below, and to compare part 2 with Lemma 2 and equation (7) of the paper of Rabelo, Zhi and Scarani.

## Sources

- The main result is derived here.
- L. Hardy, "Nonlocality for two particles without inequalities for almost all entangled states", Physical Review Letters 71 (1993), 1665–1668, https://doi.org/10.1103/PhysRevLett.71.1665 (not read; unverified).
- R. Rabelo, L. Y. Zhi and V. Scarani, "Device-independent bounds for Hardy's experiment", Physical Review Letters 109 (2012), 180401, https://doi.org/10.1103/PhysRevLett.109.180401; arXiv:1205.3280v2, Lemma 2 and equation (7) (not read; unverified).
