# Kruskal-rank identifiability of three-variable latent class models

Consider the latent class model $\mathcal M(r; \kappa_1, \kappa_2, \kappa_3)$ with three observed variables: a hidden class $Z \in \{1, \dots, r\}$ with proportions $\pi = (\pi_1, \dots, \pi_r)$, and observed variables $X_1, X_2, X_3$, conditionally independent given $Z$, where $X_j$ takes $\kappa_j$ values and has conditional law $p_{ij} = P(X_j = \cdot \mid Z = i)$ given class $i$. Let $M_j$ be the $r \times \kappa_j$ matrix whose $i$-th row is $p_{ij}$, and let $I_j$ be its Kruskal rank: the largest $I$ such that every set of $I$ rows of $M_j$ is linearly independent. Suppose that every class proportion is positive, $\pi_i > 0$ for all $i$, and that

$$I_1 + I_2 + I_3 \ge 2r + 2.$$

Then the parameters $(\pi, M_1, M_2, M_3)$ are identifiable up to label swapping: any parameter point of the model with positive class proportions and the same joint distribution of $(X_1, X_2, X_3)$ is obtained from $(\pi, M_1, M_2, M_3)$ by one permutation of the classes, applied to the proportions and to the rows of all three matrices (Allman, Matias and Rhodes 2009, Corollary 2).

This is the latent-class form of [Kruskal's theorem](../../../../Biology/phylogenetics/inference-and-comparison/identifiability-of-phylogenetic-tree-mixtures/identifiability-of-latent-structure-models/kruskal-theorem.md), which is stated for arbitrary real matrices and allows rescaling of the rows.

## Depends on

- [Latent Class Params](../../../../Biology/phylogenetics/inference-and-comparison/identifiability-of-phylogenetic-tree-mixtures/identifiability-of-latent-structure-models/latent-class-params.md)
- [Joint](../../../../Biology/phylogenetics/inference-and-comparison/identifiability-of-phylogenetic-tree-mixtures/identifiability-of-latent-structure-models/joint.md)
- [Is Kruskal Rank](../../../../Biology/phylogenetics/inference-and-comparison/identifiability-of-phylogenetic-tree-mixtures/identifiability-of-latent-structure-models/is-kruskal-rank.md)

## Proof depends on

- [Kruskal's theorem](../../../../Biology/phylogenetics/inference-and-comparison/identifiability-of-phylogenetic-tree-mixtures/identifiability-of-latent-structure-models/kruskal-theorem.md): the joint distribution is the tensor of $\operatorname{diag}(\pi) M_1$, $M_2$ and $M_3$; positive proportions keep the first Kruskal rank equal to $I_1$, and the row sums equal to one remove the rescaling

## Sources

- E. S. Allman, C. Matias and J. A. Rhodes, Identifiability of parameters in latent structure models with many observed variables, Ann. Statist. 37 (2009), 3099–3132; arXiv:0809.5032, Section 4, Corollary 2, with its proof in Section 8. <https://arxiv.org/abs/0809.5032>
