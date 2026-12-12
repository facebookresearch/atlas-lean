# Mayers–Yao: self-testing of an EPR pair and of the measuring apparatus

Mayers and Yao showed that if two black-box devices reproduce exactly the correlations of three specific measurements on each half of a maximally entangled pair of qubits, then up to local isometries their shared state is an EPR pair and their measurements are the ideal ones.

**Theorem (Mayers–Yao, 2004).** Let $|\phi^+\rangle = (|00\rangle + |11\rangle)/\sqrt{2}$ and consider, for each party, the three observables $\sigma_z$, $\sigma_x$ and $(\sigma_z + \sigma_x)/\sqrt{2}$ (measured with outcomes in $\{\pm 1\}$). Suppose two non-communicating devices share an arbitrary pure state $|\psi\rangle \in \mathcal{H}_A \otimes \mathcal{H}_B$ of arbitrary dimension and implement, on input $i \in \{0, 1, 2\}$, projective binary measurements $M_i^A$ and $M_j^B$, such that for all $i, j$ the joint outcome distribution coincides with that of the corresponding ideal measurements on $|\phi^+\rangle$. Then there are local isometries $\Phi_A : \mathcal{H}_A \to \mathbb{C}^2 \otimes \mathcal{H}_{A'}$ and $\Phi_B : \mathcal{H}_B \to \mathbb{C}^2 \otimes \mathcal{H}_{B'}$ and a state $|\mathrm{junk}\rangle_{A'B'}$ such that $(\Phi_A \otimes \Phi_B)|\psi\rangle = |\phi^+\rangle \otimes |\mathrm{junk}\rangle$ and $(\Phi_A \otimes \Phi_B)(M_i^A \otimes M_j^B)|\psi\rangle = (\sigma_i \otimes \sigma_j)|\phi^+\rangle \otimes |\mathrm{junk}\rangle$ for the ideal observables $\sigma_i, \sigma_j$.

## Expansion

The ideal correlations imply exact algebraic relations among the devices' observables on the support of the state: perfect correlations between matching settings show that each of Bob's observables acts on $|\psi\rangle$ as the corresponding Alice observable (transposed), and the correlations with the third, intermediate setting force $M_0$ and $M_1$ to anticommute on the support. Anticommuting reflections generate a representation of the Pauli group, giving a local qubit structure; a swap isometry built from the observables extracts the EPR pair. Robust versions with approximate correlations follow with error bounds polynomial in the deviation.

Key unstated prerequisites needed before this node is ready for formalization:

- Binary projective measurements as reflections and their algebraic relations on the support of a state.
- Representations of pairs of anticommuting reflections (Jordan's lemma).
- Local isometries, the swap-isometry construction and junk states.

## Depends on

- [Robust rigidity of near-optimal CHSH observables](../states-and-measurements-on-operator-algebras/robust-chsh-rigidity.md)
- [Bell basis and maximally entangled states](../bell-basis-and-maximally-entangled-states.md)

## Proof depends on

- [Robust rigidity of near-optimal CHSH observables](../states-and-measurements-on-operator-algebras/robust-chsh-rigidity.md)
- [Bell basis and maximally entangled states](../bell-basis-and-maximally-entangled-states.md)

## Sources

- D. Mayers and A. Yao, “Self testing quantum apparatus”, *Quantum Information and Computation* 4(4) (2004), 273–286, [doi:10.26421/qic4.4-3](https://doi.org/10.26421/qic4.4-3) (main theorem, stated in Section 1).
