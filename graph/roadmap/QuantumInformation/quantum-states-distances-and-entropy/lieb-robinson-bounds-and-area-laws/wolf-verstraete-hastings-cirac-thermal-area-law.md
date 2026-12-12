# Wolf–Verstraete–Hastings–Cirac: area law for mutual information in thermal states

Wolf, Verstraete, Hastings and Cirac proved that the Gibbs state of a lattice Hamiltonian at positive temperature obeys an area law: the mutual information between a region and its complement is at most $2\beta$ times the total strength of the interaction terms crossing the boundary.

**Theorem (Wolf–Verstraete–Hastings–Cirac, 2008).** Let $\Lambda$ be a finite set of sites, each carrying a finite-dimensional quantum system, and let $H = \sum_{X} h_X$ be a Hamiltonian on $\mathcal{H}_\Lambda = \bigotimes_{x \in \Lambda} \mathcal{H}_x$, where each $h_X$ is Hermitian and acts on the sites of a set $X \subseteq \Lambda$. Let $\beta > 0$ and let $\rho_\beta = e^{-\beta H}/Z$ with $Z = \mathrm{tr}\, e^{-\beta H}$, which is finite and positive. All entropies and the mutual information $I(A:B) = S(\rho_A) + S(\rho_B) - S(\rho_{AB})$ use natural logarithms (nats). For every partition $\Lambda = A \sqcup B$,

$$
I(A : B)_{\rho_\beta} \le 2 \beta \sum_{X : X \cap A \ne \emptyset, \, X \cap B \ne \emptyset} \|h_X\|.
$$

In particular, if every term has $\|h_X\| \le 1$, then $I(A : B)_{\rho_\beta} \le 2 \beta \, |\partial A|$, where $|\partial A|$ is the number of terms acting on both $A$ and $B$. Moreover, for all operators $M_A$ on $\mathcal{H}_A$ and $M_B$ on $\mathcal{H}_B$, with expectations taken in $\rho_\beta$,

$$
\bigl|\langle M_A \otimes M_B\rangle - \langle M_A\rangle\langle M_B\rangle\bigr|^2 \le 2\, \|M_A\|^2 \|M_B\|^2 \, I(A : B)_{\rho_\beta},
$$

so no division by $\|M_A\|\,\|M_B\|$ is needed and the bound holds trivially when either operator is zero.

## Expansion

The Gibbs state minimizes the free energy $F(\rho) = \mathrm{tr}(H\rho) - S(\rho)/\beta$, with $S$ in nats, over all states. Comparing $F(\rho_\beta)$ with $F(\rho_A \otimes \rho_B)$, where $\rho_A, \rho_B$ are the marginals of $\rho_\beta$, gives $I(A:B) = S(\rho_A) + S(\rho_B) - S(\rho_\beta) \le \beta \, \mathrm{tr}\bigl(H(\rho_A \otimes \rho_B - \rho_\beta)\bigr)$. A term supported in $A$ or in $B$ has the same expectation in both states, so only the boundary terms remain, and each contributes at most $2\|h_X\|$. For the correlation bound, $\langle M_A \otimes M_B\rangle - \langle M_A\rangle\langle M_B\rangle = \mathrm{tr}\bigl((\rho_{AB} - \rho_A \otimes \rho_B)(M_A \otimes M_B)\bigr)$. Its absolute value is at most $\|\rho_{AB} - \rho_A \otimes \rho_B\|_1 \|M_A\|\,\|M_B\|$. Pinsker's inequality $\|\rho - \sigma\|_1^2 \le 2 D(\rho\|\sigma)$ in nats, with $D(\rho_{AB} \| \rho_A \otimes \rho_B) = I(A:B)$, finishes the proof.

Key unstated prerequisites needed before this node is ready for formalization:

- The Gibbs variational principle (minimization of free energy) in finite dimension.
- Quantum mutual information as a relative entropy, and the quantum Pinsker inequality in nats.
- Lattice Hamiltonians as sums of local terms, and the partial traces of a state on a bipartition.

## Depends on

- [Quantum mutual information](../../quantum-shannon-theory/classical-quantum-information/quantum-mutual-information.md)
- [Finite-range and exponentially decaying quantum lattice spin systems](finite-range-quantum-lattice-spin-system.md)

## Proof depends on

- [Quantum mutual information](../../quantum-shannon-theory/classical-quantum-information/quantum-mutual-information.md)
- [Finite-range and exponentially decaying quantum lattice spin systems](finite-range-quantum-lattice-spin-system.md)
- [Gibbs variational principle for density operators](../../../Physics/thermodynamics-and-heat-transfer/foundations-of-statistical-mechanics/gibbs-variational-principle-for-density-operators.md)
- [Quantum Pinsker inequality in nats](../quantum-relative-entropy/quantum-pinsker-inequality.md)

## Sources

- M. M. Wolf, F. Verstraete, M. B. Hastings and J. I. Cirac, “Area Laws in Quantum Systems: Mutual Information and Correlations”, *Physical Review Letters* 100(7) (2008), 070502, [doi:10.1103/physrevlett.100.070502](https://doi.org/10.1103/physrevlett.100.070502) (the thermal area law for mutual information from the free-energy comparison, and the bound of connected correlations by the mutual information).
