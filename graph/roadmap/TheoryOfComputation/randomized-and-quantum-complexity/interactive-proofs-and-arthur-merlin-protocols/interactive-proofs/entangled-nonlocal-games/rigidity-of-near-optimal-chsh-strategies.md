# Rigidity of near-optimal CHSH strategies

Let $A_0, A_1$ be measurement settings on Alice's side and $B_0, B_1$ on Bob's side, observables with eigenvalues $\pm 1$ acting on a state $|\psi\rangle$, with $[A_j, B_k] = 0$. Suppose that

$$\langle\psi| (A_0 B_0 + A_0 B_1 + A_1 B_0 - A_1 B_1) |\psi\rangle \ge 2\sqrt{2} - \eta,$$

where $0 < \eta < 1$. Then

$$\|\{A_0, A_1\} |\psi\rangle\| \le 2\eta_1, \qquad \|\{B_0, B_1\} |\psi\rangle\| \le 2\eta_1, \qquad \eta_1 = 2\sqrt{\eta\sqrt{2}}.$$

## Proof sketch

McKague, Yang and Scarani write: "From (11), a suitable use of the Cauchy-Schwartz and the triangle inequalities leads to" the two bounds (Theorem 2, proof), and, in their detailed derivation, "the square of the CHSH operator is $C^{2} = 4 + [A'_{0}, A'_{1}][B'_{1}, B'_{0}]$" ("Detailed derivation of the bounds used in Theorem 2", "Derivation of (13) and (14)"). Their primed operators are the $A_j$ and $B_k$ above.

## Depends on

- [Classical and entangled values of the CHSH game](../../../../../QuantumInformation/quantum-foundations/the-chsh-game/classical-and-entangled-values-of-the-chsh-game.md)
- [Entangled strategies and the entangled value of a game](entangled-strategies-and-entangled-value.md)

## Sources

- M. McKague, T. H. Yang and V. Scarani, "Robust Self-Testing of the Singlet", Journal of Physics A 45(45), 2012; arXiv:1203.2976: the notation of Alice's and Bob's settings and the assumption $[A'_j, B'_k] = 0$ ("Circuit for self-testing"); Theorem 2, its hypothesis (11) with $0 < \epsilon < 1$ and the bounds (13) and (14) in its proof; and the supplementary "Detailed derivation of the bounds used in Theorem 2" ("Derivation of (13) and (14)").
- A. Natarajan and T. Vidick, "A Quantum Linearity Test for Robustly Verifying Entanglement", STOC 2017.
- J. F. Clauser, M. A. Horne, A. Shimony and R. A. Holt, "Proposed Experiment to Test Local Hidden-Variable Theories", Physical Review Letters 23(15), 1969.
