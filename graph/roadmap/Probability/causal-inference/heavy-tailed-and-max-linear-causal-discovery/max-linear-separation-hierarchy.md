# Hierarchy of separation criteria for a max-linear network

Let $\mathcal D=(V,E)$ be a finite directed acyclic graph with coefficient matrix $C$ whose positive off-diagonal support is exactly $\mathcal D$. For $K\subseteq V$, the critical DAG is a subgraph of the conditional reachability DAG on the same vertex set:

$$
\mathcal D_K^*(C)\subseteq \mathcal D_K^*.
$$

For pairwise disjoint $I,J,K\subseteq V$, let $I\perp_{\mathcal D} J\mid K$ denote ordinary $d$-separation in $\mathcal D$. Let $\perp_{\mathcal D^*}$ and $\perp_{C^*}$ denote $*$-separation in the conditional reachability and critical DAGs, respectively. Then

$$
I\perp_{\mathcal D}J\mid K
\ \Longrightarrow\ I\perp_{\mathcal D^*}J\mid K
\ \Longrightarrow\ I\perp_{C^*}J\mid K.
$$

The separations on the right apply to more vertex-set triples in general; neither implication reverses in general. No source DAG or observed value is involved in these comparisons.

## Depends on

- [Conditional reachability and critical DAGs of a max-linear network](max-linear-conditional-reachability-and-critical-dags.md)
- [Star separation in a derived DAG](max-linear-star-separation.md)
- [d-separation via moralization of ancestral graphs](../../../ComputerScience/machine-learning/markov-properties-and-structure-learning/the-moralization-criterion-for-d-separation/d-separated-iff-separated-by-moral-graph.md)

## Proof depends on

- [Kleene star max-times path-weight representation of max-linear SCMs](kleene-star-max-times-path-weights.md)

## Sources

- C. Améndola, C. Klüppelberg, S. L. Lauritzen, and N. M. Tran, *Conditional independence in max-linear Bayesian networks*, Annals of Applied Probability 32 (2022), 1–45, [DOI:10.1214/21-AAP1670](https://doi.org/10.1214/21-AAP1670), the critical-to-reachability inclusion in Lemma 5.3, the first two implications of Corollary 5.9, and Examples 5.8 and 5.10.
