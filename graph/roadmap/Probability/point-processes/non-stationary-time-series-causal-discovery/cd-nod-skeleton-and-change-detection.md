# CD-NOD Phase I: non-stationary mechanism detection and skeleton recovery

Under Markov and faithfulness on the augmented DAG $\mathcal{G}^{\mathrm{aug}}$ with domain/time index $C$, CD-NOD identifies every variable whose causal mechanism changes across regimes and recovers the exact undirected causal skeleton over $V$.

Let $(X, C)$ follow a non-stationary / heterogeneous-domain structural causal model over $V = \{1, \dots, d\}$ with DAG $G = (V, E)$ and augmented DAG $\mathcal{G}^{\mathrm{aug}} = (V \cup \{C\}, E^{\mathrm{aug}})$. Assume causal sufficiency among $V$ given $C$ (all shared regime-varying pseudo-confounders are functions of $C$), and assume the joint law $P(X, C)$ is Markov and faithful to $\mathcal{G}^{\mathrm{aug}}$ (the page assumes Markov and faithfulness directly on $\mathcal{G}^{\mathrm{aug}}$ over $V \cup \{C\}$; Huang et al., Section 3.2, prove the skeleton equivalence (Theorem 1) under their Assumptions 1 and 2, and for the detection equivalence show that an invariant module gives $X_i \perp C \mid \mathrm{PA}_G(X_i)$ and assume the converse).

1. **Detection of changing causal modules.** A variable $X_i$ ($i \in V$) has a non-stationary or heterogeneous causal mechanism (i.e., $(C \to X_i) \in E^{\mathrm{aug}}$) if and only if $X_i$ and $C$ are conditionally dependent given every subset of the other observed variables:

$$
(C \to X_i) \in E^{\mathrm{aug}} \iff \forall S \subseteq V \setminus \{i\}, \quad X_i \not\perp C \mid X_S.
$$

Equivalently, $X_i$ has an invariant mechanism if and only if there exists a subset $S \subseteq V \setminus \{i\}$ (in particular $S = \mathrm{PA}_G(X_i)$) such that $X_i \perp C \mid X_S$.

2. **Undirected skeleton recovery over $V$.** Two distinct variables $X_i, X_j$ ($i, j \in V$) are adjacent in the causal DAG $G$ if and only if they remain conditionally dependent given every subset of $(V \setminus \{i, j\}) \cup \{C\}$:

$$
(i, j) \text{ adjacent in } G \iff \forall S \subseteq V \setminus \{i, j\}, \quad X_i \not\perp X_j \mid X_S \text{ and } X_i \not\perp X_j \mid (X_S, C).
$$

Running the PC adjacency phase on $V \cup \{C\}$ with an exact conditional-independence oracle therefore recovers both the set of changing-mechanism nodes and the exact undirected skeleton of $G$.

## Depends on

- [Non-stationary and heterogeneous-domain structural causal model](non-stationary-scm-with-domain-index.md)
- [Independent causal changes across non-stationary regimes](independent-causal-mechanisms-and-distribution-shift.md)
- [PC adjacency phase with a d-separation oracle](../../../ComputerScience/machine-learning/markov-properties-and-structure-learning/the-pc-adjacency-phase-over-an-abstract-independ/pc-adjacency-dsep-oracle.md)
- [Adjacent vertices are not d-separated](../../../ComputerScience/machine-learning/markov-properties-and-structure-learning/the-pc-adjacency-phase-over-an-abstract-independ/not-d-separated-of-adj.md)

## Proof depends on

- [Non-stationary and heterogeneous-domain structural causal model](non-stationary-scm-with-domain-index.md)
- [PC adjacency phase with a d-separation oracle](../../../ComputerScience/machine-learning/markov-properties-and-structure-learning/the-pc-adjacency-phase-over-an-abstract-independ/pc-adjacency-dsep-oracle.md)
- [Adjacent vertices are not d-separated](../../../ComputerScience/machine-learning/markov-properties-and-structure-learning/the-pc-adjacency-phase-over-an-abstract-independ/not-d-separated-of-adj.md)

## Sources

- B. Huang, K. Zhang, J. Zhang, J. Ramsey, R. Sanchez-Romero, C. Glymour, and B. Schölkopf, *Causal discovery from heterogeneous/nonstationary data*, Journal of Machine Learning Research 21 (2020), 1–53, [JMLR](https://jmlr.org/papers/v21/19-232.html), Section 3.2, Theorem 1.
