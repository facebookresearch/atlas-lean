# Which pure two-qubit states show Hardy nonlocality

A pure two-qubit state gives a positive Hardy probability for suitable projective measurements exactly when it is entangled but not maximally entangled.

Use the terms of [Hardy's conditions and the Hardy probability](hardy-conditions.md) with $H_A = H_B = \mathbb{C}^2$, and let $\psi \in \mathbb{C}^2 \otimes \mathbb{C}^2$ be a unit vector. Call $\psi$ *entangled* if it is not of the form $u \otimes v$, and *maximally entangled* if its reduced density operator $\operatorname{tr}_B |\psi\rangle\langle\psi|$ on the first factor is $I/2$.

1. If $\psi$ is entangled and not maximally entangled, there are projective measurements $\{E^x_0, E^x_1\}$ and $\{F^y_0, F^y_1\}$, all eight projections of rank one, whose behaviour $P(a, b \mid x, y) = \langle \psi, (E^x_a \otimes F^y_b)\psi \rangle$ satisfies Hardy's conditions and has Hardy probability $P(1, 1 \mid 0, 0) > 0$.
2. If $\psi$ is maximally entangled, every choice of projective measurements whose behaviour satisfies Hardy's conditions gives Hardy probability $0$.

## Depends on

- [Hardy's conditions and the Hardy probability](hardy-conditions.md)
- [Density matrices, pure states and reduced states](../../quantum-states-distances-and-entropy/density-matrices-and-fidelity/density-matrices-and-reduced-states.md): the reduced density operator

## Proof depends on

- [Schmidt decomposition](../schmidt-decomposition.md), for part 1

## Expansion

A good expansion first finds the locator of the statement in the 1993 paper of Hardy cited below, and compares part 1 with Section III of the paper of Rai et al. and part 2 with the paragraph after equation (1) of the paper of Rabelo, Zhi and Scarani. It then states separately the choice of the outcome-$1$ vectors of $A_1$ and $B_1$ in part 1, and, in part 2, why one coefficient of $\psi$ in their product basis vanishes.

## Sources

- The main result is derived here.
- L. Hardy, "Nonlocality for two particles without inequalities for almost all entangled states", Physical Review Letters 71 (1993), 1665–1668, https://doi.org/10.1103/PhysRevLett.71.1665 (not read; unverified).
- A. Rai, M. Pivoluska, S. Sasmal, M. Banik, S. Ghosh and M. Plesch, "Self-testing quantum states via nonmaximal violation in Hardy's test of nonlocality", Physical Review A 105 (2022), 052227, https://doi.org/10.1103/PhysRevA.105.052227; arXiv:2112.06595v2, Section III (not read; unverified).
- R. Rabelo, L. Y. Zhi and V. Scarani, "Device-independent bounds for Hardy's experiment", Physical Review Letters 109 (2012), 180401, https://doi.org/10.1103/PhysRevLett.109.180401; arXiv:1205.3280v2, equation (1) and the paragraph after it (not read; unverified).
