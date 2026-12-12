# Mayers and Lo–Chau: unconditionally secure quantum bit commitment is impossible

Mayers and, independently, Lo and Chau proved that no quantum bit commitment protocol is both perfectly hiding and perfectly binding: if the receiver cannot learn the bit, the committer can switch it by a local unitary, and approximate versions hold with continuity bounds.

**Theorem (Mayers, 1997; Lo–Chau, 1997).** Consider a two-party quantum bit commitment protocol with a commit phase and an open phase, in which all parties' actions are unitary on their registers and messages (which is without loss of generality by purification). Let $|\psi_b\rangle_{AB}$ be the joint pure state after an honest commit phase with bit $b \in \{0,1\}$, with Alice holding $A$ and Bob holding $B$, and let $\rho_b^B = \mathrm{tr}_A |\psi_b\rangle\langle\psi_b|$. If the protocol is $\varepsilon$-concealing, i.e. $F(\rho_0^B, \rho_1^B) \ge 1 - \varepsilon$ for the fidelity $F(\rho, \sigma) = \|\sqrt{\rho}\sqrt{\sigma}\|_1$, then there is a unitary $U_A$ acting on Alice's system alone with $|\langle \psi_1 | (U_A \otimes I_B) | \psi_0\rangle| \ge 1 - \varepsilon$, so Alice can commit to $0$ and later open $1$, passing Bob's verification with probability at least $1 - O(\sqrt{\varepsilon})$. In particular, a perfectly concealing protocol ($\varepsilon = 0$) allows Alice to cheat with certainty, and no protocol is both concealing and binding unconditionally.

## Expansion

By Uhlmann's theorem, the fidelity of Bob's reduced states equals the maximal overlap of purifications related by a unitary on the purifying system, which is Alice's. If Bob cannot distinguish the commitments, the two purifications are related by a local unitary on $A$ up to error controlled by the fidelity, and applying it converts an honest commitment to $0$ into a state close to an honest commitment to $1$; the opening phase then passes with probability close to one by the relation between fidelity and trace distance.

Key unstated prerequisites needed before this node is ready for formalization:

- Purification of protocols and the reduction to unitary actions.
- Uhlmann's theorem and the unitary equivalence of purifications.
- Fidelity and trace distance relations (Fuchs–van de Graaf inequalities).

## Depends on

- [Uhlmann's theorem](../../quantum-states-distances-and-entropy/uhlmann-s-theorem.md)
- [Purification and unitary equivalence of purifications](../../quantum-foundations/purification-and-unitary-equivalence-of-purifications.md)

## Proof depends on

- [Uhlmann's theorem](../../quantum-states-distances-and-entropy/uhlmann-s-theorem.md)
- [Purification and unitary equivalence of purifications](../../quantum-foundations/purification-and-unitary-equivalence-of-purifications.md)

## Sources

- D. Mayers, “Unconditionally Secure Quantum Bit Commitment is Impossible”, *Physical Review Letters* 78(17) (1997), 3414–3417, [doi:10.1103/physrevlett.78.3414](https://doi.org/10.1103/physrevlett.78.3414) (main results of both letters).
- H.-K. Lo and H. F. Chau, “Is Quantum Bit Commitment Really Possible?”, *Physical Review Letters* 78(17) (1997), 3410–3413, [doi:10.1103/PhysRevLett.78.3410](https://doi.org/10.1103/PhysRevLett.78.3410).
