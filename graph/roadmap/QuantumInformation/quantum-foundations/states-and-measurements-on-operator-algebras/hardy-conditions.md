# Hardy's conditions and the Hardy probability

Hardy's conditions ask three joint outcomes of a two-party experiment with two binary measurements per party to have probability zero; the Hardy probability is the probability of a fourth joint outcome.

A *behaviour* is a family of probability distributions $P(\cdot, \cdot \mid x, y)$ on $\{0, 1\} \times \{0, 1\}$, one for each pair of settings $x, y \in \{0, 1\}$. Read $P(a, b \mid x, y)$ as the probability that Alice's measurement $A_x$ gives $a$ and Bob's measurement $B_y$ gives $b$.

- The behaviour *satisfies Hardy's conditions* if

$$P(1, 0 \mid 0, 1) = 0, \qquad P(0, 1 \mid 1, 0) = 0, \qquad P(1, 1 \mid 1, 1) = 0.$$

- Its *Hardy probability* is $P(1, 1 \mid 0, 0)$.
- It is *local* if there are a probability space $(\Lambda, \mu)$ and, for each $x$ and $y$, measurable functions $\lambda \mapsto p_A(\cdot \mid x, \lambda)$ and $\lambda \mapsto p_B(\cdot \mid y, \lambda)$ with values in the probability distributions on $\{0, 1\}$, such that $P(a, b \mid x, y) = \int_\Lambda p_A(a \mid x, \lambda)\, p_B(b \mid y, \lambda)\, d\mu(\lambda)$ for all $a, b, x, y$.
- It is *finite-dimensional quantum* if there are finite-dimensional complex Hilbert spaces $H_A$ and $H_B$, a density operator $\rho$ on $H_A \otimes H_B$, and for each $x$ and $y$ positive operators $E^x_0 + E^x_1 = I$ on $H_A$ and $F^y_0 + F^y_1 = I$ on $H_B$ (two-outcome measurements), such that $P(a, b \mid x, y) = \operatorname{tr}\bigl(\rho\,(E^x_a \otimes F^y_b)\bigr)$. The measurements are *projective* when every $E^x_a$ and $F^y_b$ is an orthogonal projection, either of the two possibly $0$, and the state is *pure* when $\rho = |\psi\rangle\langle\psi|$ for a unit vector $\psi$.

## Depends on

- [Two-player nonlocal games: classical and entangled values](../two-player-nonlocal-games-classical-and-entangled-values.md): deterministic and shared-randomness strategies, and finite-dimensional tensor-product strategies

## Expansion

A good expansion first finds the locators of these definitions in the two papers of Hardy cited below, and compares the labelling of the conditions with Section II, equations (1a)–(1d), of the paper by Rai, Pivoluska, Sasmal, Banik, Ghosh and Plesch. It then gives the local and the finite-dimensional quantum behaviours pages of their own.

## Sources

- L. Hardy, "Quantum mechanics, local realistic theories, and Lorentz-invariant realistic theories", Physical Review Letters 68 (1992), 2981–2984, https://doi.org/10.1103/PhysRevLett.68.2981 (not read; unverified).
- L. Hardy, "Nonlocality for two particles without inequalities for almost all entangled states", Physical Review Letters 71 (1993), 1665–1668, https://doi.org/10.1103/PhysRevLett.71.1665 (not read; unverified).
- A. Rai, M. Pivoluska, S. Sasmal, M. Banik, S. Ghosh and M. Plesch, "Self-testing quantum states via nonmaximal violation in Hardy's test of nonlocality", Physical Review A 105 (2022), 052227, https://doi.org/10.1103/PhysRevA.105.052227; arXiv:2112.06595v2, Section II, equations (1a)–(1d), for the labelling of the conditions (not read; unverified).
