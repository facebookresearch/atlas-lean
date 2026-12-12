# Identifiability of two-class stochastic block models on at least 16 nodes

Take two node classes and block-model parameters $(p, W)$ with both class probabilities $p_1, p_2 \in (0, 1)$, $p_1 + p_2 = 1$, and symmetric connection probabilities $W_{11}, W_{12} = W_{21}, W_{22} \in [0, 1]$: on a finite vertex set $V$ the classes of the nodes are independent with law $p$, and given the classes the edges are independent, the edge $uv$ being present with probability $W_{z(u) z(v)}$. If $V$ has at least $16$ nodes, the parameters are strictly identifiable up to label swapping among the parameters whose connection probabilities $W_{11}$, $W_{12}$ and $W_{22}$ are distinct: two such parameter points with the same law of the random graph on $V$ coincide after possibly exchanging the two classes (Allman, Matias and Rhodes 2009, Theorem 7).

Without the label swap the law does not determine the parameters: [label swapping breaks injectivity of the SBM law](not-injective-sbm-graph-pmf-of-relabel-n.md).

## Depends on

- [Admissible stochastic block-model parameters](sbmadmissible.md)
- [Block-model graph law as a probability mass function](sbm-graph-pmf.md)

## Proof depends on

- [The four-node conditional subgraph matrix of the two-class block model has full row rank](two-class-block-model-identifiability-proof/four-node-conditional-subgraph-matrix-full-rank.md)
- [Three edge-disjoint grid subgraphs with full-rank conditional matrices](two-class-block-model-identifiability-proof/edge-disjoint-grid-subgraphs-full-rank.md): with $m = 4$, on $16$ nodes
- [Kruskal’s rank criterion for three-variable latent class models](../../../Probability/statistical-estimation/likelihood-fisher-information-and-efficiency/likelihood-and-maximum-likelihood-estimators/hidden-markov-and-latent-structure-models/kruskal-criterion-for-three-variable-latent-class-models.md): applied to the marginal law of the three edge-disjoint subgraphs, with the joint class assignment of the nodes as hidden variable

## Sources

- E. S. Allman, C. Matias and J. A. Rhodes, Identifiability of parameters in latent structure models with many observed variables, Ann. Statist. 37 (2009), 3099–3132; arXiv:0809.5032, Section 6.2, Theorem 7, with its proof in Section 8. <https://arxiv.org/abs/0809.5032>
