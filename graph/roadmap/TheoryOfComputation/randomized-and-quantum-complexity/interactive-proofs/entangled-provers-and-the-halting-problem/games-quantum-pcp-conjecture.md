# Games quantum PCP conjecture

**Conjecture (Games quantum PCP conjecture, prover-efficient $\mathrm{MIP}^*$ formulation).** For every language $L \in \mathrm{QMA}$ (viewing $L \subseteq \{0, 1\}^*$ as the promise problem $(L, \overline{L})$), there exist a classical probabilistic polynomial-time verifier $V$ that exchanges $O(\log n)$-bit questions and $O(1)$-bit answers on inputs of length $n$, and quantum polynomial-time honest provers $P_1, \dots, P_k$, such that:

- (completeness) if $x \in L$, then there exists a $\mathrm{poly}(|x|)$-qubit state $|\psi\rangle$ such that $P_1, \dots, P_k$, given $(x, |\psi\rangle^{\otimes \mathrm{poly}(|x|)})$ in the setup phase to prepare their shared entangled state in quantum polynomial time and running in quantum polynomial time during the interaction phase, cause $V$ on input $x$ to accept with probability at least $2/3$;
- (soundness) if $x \notin L$, then for any (not necessarily efficient) entangled provers $P_1^*, \dots, P_k^*$, $V$ on input $x$ interacting with $P_1^*, \dots, P_k^*$ accepts with probability at most $1/3$.

## Status

The cited sources pose this as an open conjecture in the versions cited; this page does not certify its present status.

The games variant of the quantum PCP conjecture was first proposed by Fitzsimons and Vidick (ITCS 2015) and stated in Natarajan and Vidick (FOCS 2018, Conjecture 1.1) as the $\mathrm{QMA}$-hardness of deciding, given an explicit description of a classical multiplayer nonlocal game $G$, whether its entangled value $\omega^*(G)$ (the supremum of the provers' acceptance probability over finite-dimensional entangled strategies) is at least $2/3$ or at most $1/3$. Natarajan and Vidick (FOCS 2018, Theorem 1.2 and Corollary 6.14 in arXiv:1801.03821v2) claimed a proof under polynomial-time randomized Karp reductions using a $7$-prover one-round $\mathrm{MIP}^*$ protocol with $O(\log n)$-bit communication.

Natarajan and Nirkhe (arXiv:2403.13084v1, 2024, Abstract and Section 4) subsequently documented two flaws that invalidate that proof: (i) its dependence on an earlier flawed proof of quantum soundness of the plane-vs-point low-degree test (replaced in the $\mathrm{MIP}^* = \mathrm{RE}$ work only with $\mathrm{polylog}(n)$ questions), and (ii) an error (identified by Alex Lombardi) in the tensor-power energy amplification step, where the operator norm stays $O(1)$ while the Pauli $1$-norm (the sum of absolute values of coefficients in a Pauli decomposition of the amplified Hamiltonian) grows exponentially, destroying the constant promise gap upon renormalization. Lemma 6 of arXiv:2403.13084v1 gives the corrected norm bound for tensor-power amplification, while noting that it is unknown whether any $\mathrm{QMA}$-complete family of local Hamiltonians has bounded Pauli $1$-norm suitable for amplification.

Without prover efficiency, $\mathrm{MIP}^* = \mathrm{RE}$ and Natarajan and Zhang's refinement $\mathrm{MIP}^*[q = O(1), a = O(\mathrm{polylog}\,n)] = \mathrm{RE}$ under quasi-polynomial-time reductions (cited as Theorem 3, Section 2.2 of arXiv:2403.13084v1) already place all of $\mathrm{RE}$ (hence $\mathrm{QMA}$) in succinct $\mathrm{MIP}^*$; however, for the known honest-prover strategy in $\mathrm{MIP}^* = \mathrm{RE}$, the prover runtime for $\mathrm{NTIME}[t(n)]$ scales as $\mathrm{poly}(t(n))$ with the best known bound $t(n) = \exp(n)$ for $\mathrm{QMA}$, and Natarajan and Nirkhe write that "we do not know how a quantum prover could compute entries of $\pi$ in time less than $t(n)$" (Section 1.4, p. 6). Natarajan and Nirkhe formulate the prover-efficient version stated above (Conjecture 2, p. 5) and write that "a construction is not known" (Section 1.4, p. 5) and that "it is now open whether QMA can be put in $\mathrm{MIP}^*[q = O(\log n), a = O(\log n)]$ with efficient provers even if Vidick's original low-degree result is recovered" (Section 4, p. 9).

## Depends on

- [QMA for promise problems](../../local-hamiltonian-problem/qmapromise.md)

## Informally uses

- [Entangled strategies and the entangled value of a game](../entangled-nonlocal-games/entangled-strategies-and-entangled-value.md)
- [The class MIP* of languages with entangled two-prover proofs](the-class-mip-star.md)
- [MIP* = RE (Ji, Natarajan, Vidick, Wright, Yuen)](mip-star-equals-re.md)
- [Pauli basis test with polylogarithmic question length](introspectable-pauli-basis-test.md)
- [Quantum PCP conjecture](../../local-hamiltonian-problem/quantum-pcp-conjecture.md)

## Sources

- Joseph Fitzsimons and Thomas Vidick, "A multiprover interactive proof system for the local Hamiltonian problem", *Proceedings of the 2015 Conference on Innovations in Theoretical Computer Science (ITCS 2015)*, ACM, 2015, pp. 103–112, doi:[10.1145/2688073.2688094](https://doi.org/10.1145/2688073.2688094) (origin of the games quantum PCP conjecture, as cited in Natarajan–Vidick 2018 and Natarajan–Nirkhe 2024).
- Anand Natarajan and Thomas Vidick, "Low-Degree Testing for Quantum States, and a Quantum Entangled Games PCP for QMA", *2018 IEEE 59th Annual Symposium on Foundations of Computer Science (FOCS 2018)*, IEEE, 2018, pp. 731–742, doi:[10.1109/FOCS.2018.00075](https://doi.org/10.1109/FOCS.2018.00075); read in arXiv:1801.03821v2 ([arXiv](https://arxiv.org/abs/1801.03821)): Conjecture 1.1, Theorem 1.2, Corollary 6.13 and Corollary 6.14 (invalidated as documented in Natarajan–Nirkhe 2024).
- Anand Natarajan and Chinmay Nirkhe, "The status of the quantum PCP conjecture (games version)", arXiv:2403.13084v1 ([arXiv](https://arxiv.org/abs/2403.13084)), 2024: Abstract, Sections 1.3–1.4, Conjecture 2 (p. 5), Section 2.2 (Theorem 3), Section 4 (pp. 9–14, analysis of the Pauli $1$-norm error in Natarajan–Vidick 2018), and Lemma 6.
