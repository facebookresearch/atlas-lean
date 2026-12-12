# Generic identifiability of latent class models with fixed positive class proportions

Let $\mathcal M(r; k_1, \dots, k_p)$ be a latent class model with $p \ge 3$ observed variables, and let $S_1 \sqcup S_2 \sqcup S_3$ be a partition of the observed variables into three nonempty parts with $\kappa_t = \prod_{j \in S_t} k_j$ and

$$\min(r, \kappa_1) + \min(r, \kappa_2) + \min(r, \kappa_3) \ge 2r + 2.$$

Fix class proportions $\pi = (\pi_1, \dots, \pi_r)$ with every $\pi_i > 0$ and $\sum_i \pi_i = 1$, and consider the submodel whose parameters are only the conditional laws $p_{ij} = P(X_j = \cdot \mid Z = i)$, the proportions being held at $\pi$. Then these parameters are generically identifiable up to label swapping: there is a polynomial $Q$ in the conditional probabilities that is nonzero at some parameter point of the submodel and such that, at every parameter point of the submodel where $Q$ does not vanish, any parameter point of the submodel with the same joint distribution of the observed variables is obtained by one permutation $\sigma$ of the classes preserving the fixed weights, $\pi_{\sigma(i)}=\pi_i$ for every $i$ (Allman, Matias and Rhodes 2009, Theorem 4, second assertion).

The first assertion of the same theorem, with the proportions among the parameters, is [generic identifiability of latent class models](../../../../../Biology/phylogenetics/inference-and-comparison/identifiability-of-phylogenetic-tree-mixtures/identifiability-of-latent-structure-models/generic-identifiable.md).

## Depends on

- [Latent Class Params](../../../../../Biology/phylogenetics/inference-and-comparison/identifiability-of-phylogenetic-tree-mixtures/identifiability-of-latent-structure-models/latent-class-params.md)
- [Joint](../../../../../Biology/phylogenetics/inference-and-comparison/identifiability-of-phylogenetic-tree-mixtures/identifiability-of-latent-structure-models/joint.md)
- [Coords](../../../../../Biology/phylogenetics/inference-and-comparison/identifiability-of-phylogenetic-tree-mixtures/identifiability-of-latent-structure-models/coords.md)

## Proof depends on

- [Kruskal’s rank criterion for three-variable latent class models](kruskal-criterion-for-three-variable-latent-class-models.md): applied to the three grouped variables; because the two ordered weight vectors agree, the common permutation must preserve them.
- [Generic rank of row-wise tensor products of matrices](../../../../../LinearAlgebra/matrix-algebra/tensor-contractions-and-kronecker-products/generic-rank-of-row-wise-tensor-products.md): the grouped variables have generic Kruskal ranks $\min(r, \kappa_t)$; with the proportions positive, Kruskal's condition involves the conditional probabilities only

## Remarks

Two other applications in Allman, Matias and Rhodes (§7) concern distributions with nonparametric factors:

- **Nonparametric mixtures of product measures (Theorem 8).** Let $s\ge 1$ be a known number of components and let $d\ge 3$ be the number of coordinates. On $\mathbb R^d$, consider $P=\sum_{i=1}^s w_i\bigotimes_{j=1}^d\mu_i^j$, with $w_i>0$, $\sum_{i=1}^s w_i=1$, and each $\mu_i^j$ a Borel probability measure on $\mathbb R$. If, for every $j$, the family $(\mu_i^j)_{i=1}^s$ is linearly independent in the real vector space of finite signed measures, then $P$ determines the weights and factor measures up to a common permutation of components.
- **Nonparametric mixtures with independent blocks (Theorem 9).** The analogous pointwise conclusion holds for $d\ge 3$ blocks of positive integer dimensions $b_1,\ldots,b_d$, with each $\mu_i^j$ now an absolutely continuous probability measure on $\mathbb R^{b_j}$ and with linear independence of the $s$ factor measures in each block. The mixture law is on $\prod_{j=1}^d\mathbb R^{b_j}$; no independence among coordinates within an individual block is required.

## Sources

- E. S. Allman, C. Matias and J. A. Rhodes, Identifiability of parameters in latent structure models with many observed variables, Ann. Statist. 37 (2009), 3099–3132; arXiv:0809.5032, Section 5, Theorem 4, with the discussion after Corollary 3 in Section 4 and the proof of Theorem 4 (Lemmas 12–14) in Section 8. <https://arxiv.org/abs/0809.5032>
- E. S. Allman, C. Matias and J. A. Rhodes, *Identifiability of parameters in latent structure models with many observed variables*, Annals of Statistics 37 (2009), 3099–3132, §2 (algebraic terminology, arXiv p. 8), §5 (Theorem 4, arXiv p. 13), and §8 (proof, arXiv pp. 22–24). The separate applications are Theorem 6 in §6.1, Theorem 7 in §6.2, and Theorems 8–9 in §7 (arXiv pp. 15, 17–19). <https://arxiv.org/pdf/0809.5032>
