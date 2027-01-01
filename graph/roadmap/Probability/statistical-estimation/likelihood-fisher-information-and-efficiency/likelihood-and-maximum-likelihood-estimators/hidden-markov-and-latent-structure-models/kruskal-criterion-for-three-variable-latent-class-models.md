# Kruskal's rank criterion for three-variable latent class models

Let $r,\kappa_1,\kappa_2,\kappa_3$ be positive integers and write $[m]=\{1,\ldots,m\}$ for every positive integer $m$. Fix the number $r$ of latent classes. A parameter tuple consists of a probability vector $\pi=(\pi_1,\ldots,\pi_r)$ and three real matrices $M_j$ of size $r\times\kappa_j$, for $j\in[3]$, with nonnegative entries and row sums one. The observed joint law has entries

$$
P(x_1,x_2,x_3)=\sum_{i=1}^r \pi_i\prod_{j=1}^3 M_j(i,x_j),\qquad x_j\in[\kappa_j]\text{ for each }j\in[3].
$$

Suppose $\pi_i>0$ for all $i\in[r]$. For each $j\in[3]$, let $I_j$ be the row Kruskal rank of $M_j$: the largest $t\in\{0,\ldots,r\}$ such that every selection of $t$ distinct rows is linearly independent over $\mathbb R$, with the empty selection independent. If $I_1+I_2+I_3\ge 2r+2$, then $P$ determines the entire parameter tuple up to a common permutation of the $r$ classes. Precisely, if another parameter tuple $(\pi',M'_1,M'_2,M'_3)$ in the same model gives $P$, then there is a permutation $\sigma$ of $[r]$ such that $\pi'_i=\pi_{\sigma(i)}$ and $M'_j(i,u)=M_j(\sigma(i),u)$ for all $i\in[r]$, $j\in[3]$, and $u\in[\kappa_j]$.

## Proof depends on

- [Kruskal's theorem](../../../../../Biology/phylogenetics/inference-and-comparison/identifiability-of-phylogenetic-tree-mixtures/identifiability-of-latent-structure-models/kruskal-theorem.md). Absorb each weight into the corresponding row of $M_1$. Positive weights leave the row Kruskal rank unchanged. The rows in the second and third factors sum to one, fixing their rescaling factors and hence those in the first factor. The row sums of the first weighted matrix give the weights, and dividing those rows by their positive weights recovers $M_1$.

## Sources

- E. S. Allman, C. Matias and J. A. Rhodes, *Identifiability of parameters in latent structure models with many observed variables*, Annals of Statistics 37 (2009), 3099–3132, §4, Theorem 1 and Corollary 2 (arXiv pp. 11–12), and §8, proof of Corollary 2 (arXiv p. 21). <https://arxiv.org/pdf/0809.5032>
