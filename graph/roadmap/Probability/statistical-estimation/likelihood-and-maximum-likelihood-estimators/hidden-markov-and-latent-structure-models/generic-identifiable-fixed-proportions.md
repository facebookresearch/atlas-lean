# Generic identifiability of latent class models with fixed positive class proportions

Let $\mathcal M(r; k_1, \dots, k_p)$ be a latent class model with $p \ge 3$ observed variables, and let $S_1 \sqcup S_2 \sqcup S_3$ be a partition of the observed variables into three nonempty parts with $\kappa_t = \prod_{j \in S_t} k_j$ and

$$\min(r, \kappa_1) + \min(r, \kappa_2) + \min(r, \kappa_3) \ge 2r + 2.$$

Fix class proportions $\pi = (\pi_1, \dots, \pi_r)$ with every $\pi_i > 0$ and $\sum_i \pi_i = 1$, and consider the submodel whose parameters are only the conditional laws $p_{ij} = P(X_j = \cdot \mid Z = i)$, the proportions being held at $\pi$. Then these parameters are generically identifiable up to label swapping: there is a polynomial $Q$ in the conditional probabilities that is nonzero at some parameter point of the submodel and such that, at every parameter point of the submodel where $Q$ does not vanish, any parameter point of the submodel with the same joint distribution of the observed variables is obtained by one permutation of the classes (Allman, Matias and Rhodes 2009, Theorem 4, second assertion).

The first assertion of the same theorem, with the proportions among the parameters, is [generic identifiability of latent class models](../../../../Biology/phylogenetics/inference-and-comparison/identifiability-of-phylogenetic-tree-mixtures/identifiability-of-latent-structure-models/generic-identifiable.md).

## Depends on

- [Latent Class Params](../../../../Biology/phylogenetics/inference-and-comparison/identifiability-of-phylogenetic-tree-mixtures/identifiability-of-latent-structure-models/latent-class-params.md)
- [Joint](../../../../Biology/phylogenetics/inference-and-comparison/identifiability-of-phylogenetic-tree-mixtures/identifiability-of-latent-structure-models/joint.md)
- [Coords](../../../../Biology/phylogenetics/inference-and-comparison/identifiability-of-phylogenetic-tree-mixtures/identifiability-of-latent-structure-models/coords.md)

## Proof depends on

- [Kruskal-rank identifiability of three-variable latent class models](kruskal-rank-identifiability-three-variables.md): applied to the three grouped variables
- [Generic rank of row-wise tensor products of matrices](../../../../LinearAlgebra/matrix-algebra/tensor-contractions-and-kronecker-products/generic-rank-of-row-wise-tensor-products.md): the grouped variables have generic Kruskal ranks $\min(r, \kappa_t)$; with the proportions positive, Kruskal's condition involves the conditional probabilities only

## Sources

- E. S. Allman, C. Matias and J. A. Rhodes, Identifiability of parameters in latent structure models with many observed variables, Ann. Statist. 37 (2009), 3099–3132; arXiv:0809.5032, Section 5, Theorem 4, with the discussion after Corollary 3 in Section 4 and the proof of Theorem 4 (Lemmas 12–14) in Section 8. <https://arxiv.org/abs/0809.5032>
