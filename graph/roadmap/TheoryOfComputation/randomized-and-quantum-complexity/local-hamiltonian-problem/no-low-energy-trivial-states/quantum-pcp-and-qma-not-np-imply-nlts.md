# Constant-gap QMA-hardness under classical polynomial-time reductions implies NLTS if NP differs from QMA

Assume the constant-relative-gap local Hamiltonian problem is QMA-hard under **classical polynomial-time many-one reductions**. That is, for some fixed $\varepsilon>0$, every QMA promise problem has a deterministic classical polynomial-time map to instances $(H,a)$: yes inputs give ground energy $E_0(H)\le a$, and no inputs give $E_0(H)\ge a+\varepsilon m$. Here $H$ is a sum of $m$ norm-bounded terms on particles of fixed local dimension. In the bounded-degree NLTS setting, both the number of particles in each term and the number of terms meeting each particle are bounded by constants. If $\mathrm{QMA}\ne\mathrm{NP}$, then there are families of such Hamiltonians with no low-energy trivial states: for any fixed circuit depth, all sufficiently large members have no state of energy below $E_0(H)+\varepsilon m/2$ prepared from a product state by a circuit of that depth with bounded-size gates.

The reduction assumption is stronger than [Aharonov, Arad and Vidick’s Conjecture 1.3](../quantum-pcp/gap-amplification.md), which permits a quantum polynomial-time reduction.

## Proof sketch

If one fixed depth sufficed to prepare a state within $\varepsilon m/2$ of the ground energy on every yes instance, the preparing circuit would be a classical witness. Each local term’s expectation can be evaluated by restricting the circuit to that term’s bounded light cone. The promise gap separates those witnesses from every state on a no instance. This would place the gapped problem in NP. Composing its verifier with the assumed **classical** reduction from the QMA-complete 2-local Hamiltonian problem would then give an NP verifier for that complete problem, contradicting $\mathrm{QMA}\ne\mathrm{NP}$.

## Depends on

- [The NLTS property and the Freedman-Hastings conjecture](no-low-energy-trivial-states-property.md)
- [The relative promise gap for local Hamiltonians](../quantum-pcp/relative-promise-gap.md)
- [QMA for promise problems](../qmapromise.md)
- [Polynomial-time reduction between promise problems](../promise-reduces.md)

## Proof depends on

- [The 2-local Hamiltonian problem is QMA-complete](../local-hamiltonian-qma-complete.md)

## Sources

- F. Brandão and A. Harrow, [*Product-state Approximations to Quantum Ground States*](https://arxiv.org/abs/1310.0017v2), §1.1, Conjecture 2 and the discussion of NP witnesses on p. 4 (constant-error energy hardness). For the Karp reduction convention on promise problems and the starting QMA-complete problem, see J. Watrous, [*Quantum Computational Complexity*](https://arxiv.org/abs/0804.3401v1), p. 3 and Theorem 8.
- D. Aharonov, I. Arad, Z. Landau and U. Vazirani, [*The Detectability Lemma and Quantum Gap Amplification*](https://arxiv.org/abs/0811.3412v1), §8, Conjecture 8.4: the authors explicitly ask for an efficient **classical** transformation in the zero-energy $k$-QSAT formulation; see footnote 2 for the perfect-completeness distinction.
- D. Aharonov, I. Arad and T. Vidick, [*The Quantum PCP Conjecture*](https://arxiv.org/abs/1309.7495v1), Conjecture 1.3 (quantum reductions) and §4, pp. 24–25 (the constant-depth witness argument).
- M. H. Freedman and M. B. Hastings, [*Quantum Systems on Non-k-Hyperfinite Complexes: A Generalization of Classical Statistical Mechanics on Expander Graphs*](https://arxiv.org/abs/1301.1363v2), introduction, p. 2, and §1, pp. 6–7 (trivial states as classical energy witnesses).
