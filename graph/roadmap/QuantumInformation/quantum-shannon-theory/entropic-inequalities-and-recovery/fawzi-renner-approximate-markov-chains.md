# Fawzi–Renner: conditional mutual information bounds recoverability

Fawzi and Renner proved that for every tripartite quantum state a recovery channel acting on the conditioning system alone reconstructs the full state from its marginal approximately, with fidelity controlled by the conditional mutual information.

**Theorem (Fawzi–Renner, 2015).** For every state $\rho_{ABC}$ on finite-dimensional systems $A$, $B$, $C$ there exists a quantum channel $\mathcal{R}_{B \to BC}$ such that

$$
I(A : C | B)_\rho \ge -2 \log_2 F\bigl(\rho_{ABC}, (\mathrm{id}_A \otimes \mathcal{R}_{B \to BC})(\rho_{AB})\bigr),
$$

where $I(A : C|B) = S(AB) + S(BC) - S(B) - S(ABC)$ is the conditional mutual information in bits and $F(\rho, \sigma) = \|\sqrt{\rho}\sqrt{\sigma}\|_1$ is the fidelity. In particular the fidelity is positive. The recovered state $(\mathrm{id}_A \otimes \mathcal{R})(\rho_{AB})$ has fidelity at least $2^{-I(A:C|B)_\rho/2}$ with $\rho_{ABC}$. This is a statement about recovery of $\rho_{ABC}$; the recovered state is not claimed to be an exact quantum Markov chain. At $I(A : C | B)_\rho = 0$ it gives exact recovery $\rho_{ABC} = (\mathrm{id}_A \otimes \mathcal{R})(\rho_{AB})$; the exact characterization of this case by the Petz map is the linked page.

## Expansion

The proof passes to many copies. One-shot smooth entropies and the quantum asymptotic equipartition property bound the min- and max-entropy terms of $\rho^{\otimes n}$ by $n$ times von Neumann quantities. A symmetry argument over permutations of the copies controls the fidelity of a recovery map acting on $n$ copies by the conditional mutual information. A single-copy recovery channel with the stated bound is then extracted as $n \to \infty$. Later work showed that a universal recovery map of rotated Petz form can be chosen.

Key unstated prerequisites needed before this node is ready for formalization:

- Conditional mutual information and strong subadditivity.
- One-shot (smooth min- and max-) entropies and the quantum asymptotic equipartition property.
- Permutation-symmetry arguments relating many-copy recovery to single-copy recovery, and the passage from the many-copy bound to a single-copy channel.

## Depends on

- [Fidelity of positive semidefinite matrices](../../quantum-states-distances-and-entropy/density-matrices-and-fidelity/root-fidelity.md)
- [Petz recovery map and saturation of data processing and strong subadditivity](petz-recovery-map-and-ssa-equality-condition.md)

## Proof depends on

- [Fidelity of positive semidefinite matrices](../../quantum-states-distances-and-entropy/density-matrices-and-fidelity/root-fidelity.md)
- [Petz recovery map and saturation of data processing and strong subadditivity](petz-recovery-map-and-ssa-equality-condition.md)
- [Tomamichel–Colbeck–Renner: the fully quantum asymptotic equipartition property](tomamichel-colbeck-renner-quantum-aep.md)

## Sources

- O. Fawzi and R. Renner, “Quantum Conditional Mutual Information and Approximate Markov Chains”, *Communications in Mathematical Physics* 340(2) (2015), 575–611, [doi:10.1007/s00220-015-2466-x](https://doi.org/10.1007/s00220-015-2466-x) (main theorem: the fidelity lower bound $I(A:C|B) \ge -2\log_2 F$ for a recovery channel on $B$, stated in the introduction and proved in the body of the paper).
