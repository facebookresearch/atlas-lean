# Light-cone locality theorem for depth-p QAOA

In depth-$p$ QAOA for a local graph or hypergraph cost Hamiltonian $C = \sum_{e \in E} C_e$, the expectation of each clause $C_e$ depends solely on the induced subgraph within graph distance $p$ of $e$, making low-depth QAOA a strictly local quantum algorithm.

Let $G = (V, E)$ be a finite graph (or hypergraph) and let $C = \sum_{e \in E} C_e$ be a diagonal cost Hamiltonian where each term $C_e$ acts nontrivially only on the vertices of $e$ and all terms commute pairwise ($[C_e, C_{e'}] = 0$). For a depth $p \ge 1$, real angles $(\boldsymbol{\gamma}, \boldsymbol{\beta}) \in \mathbb{R}^{2p}$, and an edge $e \in E$, let $U_p(\boldsymbol{\gamma}, \boldsymbol{\beta}) = \prod_{j=p}^1 e^{-i \beta_j B} e^{-i \gamma_j C}$ and let $G_p(e) = (V_p(e), E_p(e))$ denote the subgraph induced by all vertices at graph distance at most $p$ from $e$.

Then the Heisenberg-evolved clause observable $U_p(\boldsymbol{\gamma}, \boldsymbol{\beta})^\dagger C_e U_p(\boldsymbol{\gamma}, \boldsymbol{\beta})$ acts as the identity outside $V_p(e)$ and depends only on the terms $\{C_{e'} : e' \in E_p(e)\}$ and single-qubit mixers $\{X_v : v \in V_p(e)\}$. Consequently, the expectation $\langle \boldsymbol{\gamma}, \boldsymbol{\beta} | C_e | \boldsymbol{\gamma}, \boldsymbol{\beta} \rangle$ depends solely on the isomorphism type (and edge weights) of the radius-$p$ neighborhood $G_p(e)$.

## Proof sketch

Proceed by induction on $p$. For any operator $O$ supported on a vertex set $S \subseteq V$, conjugating by $e^{i\beta B} (\cdot) e^{-i\beta B} = \prod_{v \in V} e^{i\beta X_v} (\cdot) e^{-i\beta X_v}$ cancels every qubit $v \notin S$, preserving the support $S$. Conjugating next by $e^{i\gamma C} (\cdot) e^{-i\gamma C} = \prod_{e' \in E} e^{i\gamma C_{e'}} (\cdot) e^{-i\gamma C_{e'}}$ cancels every edge $e'$ disjoint from $S$, expanding the support by at most one graph step to $N_1(S)$. Iterating $p$ layers restricts the support to the radius-$p$ neighborhood $V_p(e)$.

## Depends on

- [Quantum Approximate Optimization Algorithm (QAOA) ansatz](qaoa-variational-ansatz-and-cost-hamiltonian.md)
- [Unitary evolution and elementary gates](../../../../QuantumInformation/quantum-foundations/unitary-evolution-and-elementary-gates.md)
- [Pauli strings and the Pauli group modulo $i$ as a Heisenberg group](../../../../QuantumInformation/quantum-foundations/pauli-groups-and-clifford-observables/pauli-group-modulo-i.md)

## Proof depends on

- [Quantum Approximate Optimization Algorithm (QAOA) ansatz](qaoa-variational-ansatz-and-cost-hamiltonian.md)
- [Unitary evolution and elementary gates](../../../../QuantumInformation/quantum-foundations/unitary-evolution-and-elementary-gates.md)
- [Pauli strings and the Pauli group modulo $i$ as a Heisenberg group](../../../../QuantumInformation/quantum-foundations/pauli-groups-and-clifford-observables/pauli-group-modulo-i.md)

## Sources

- J. Basso, E. Farhi, K. Marwaha, B. Villalonga, and L. Zhou, *The Quantum Approximate Optimization Algorithm at High Depth for MaxCut on Large-Girth Regular Graphs and the Sherrington-Kirkpatrick Model*, in 17th Conference on the Theory of Quantum Computation, Communication and Cryptography (TQC 2022), LIPIcs 232 (2022), 7:1–7:21, §2, [DOI:10.4230/LIPIcs.TQC.2022.7](https://doi.org/10.4230/LIPIcs.TQC.2022.7).
- Z. Wang, S. Hadfield, Z. Jiang, and E. G. Rieffel, *Quantum approximate optimization algorithm for MaxCut: A fermionic view*, Physical Review A 97(2) (2018), 022304, §II, [DOI:10.1103/PhysRevA.97.022304](https://doi.org/10.1103/PhysRevA.97.022304).
