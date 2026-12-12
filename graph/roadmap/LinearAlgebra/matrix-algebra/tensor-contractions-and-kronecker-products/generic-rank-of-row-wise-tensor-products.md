# Generic rank of row-wise tensor products of matrices

Let $r, q, a_1, \dots, a_q$ be positive integers. For real matrices $A_1, \dots, A_q$ with $r$ rows each, $A_i$ of size $r \times a_i$, the row-wise tensor product $A = A_1 \otimes_{\mathrm{row}} \cdots \otimes_{\mathrm{row}} A_q$ is the $r \times a$ matrix, $a = \prod_i a_i$, whose $i$-th row is the tensor product of the $i$-th rows of the $A_j$: its entry in row $i$ and column $(l_1, \dots, l_q)$ is $\prod_j A_j(i, l_j)$. The Kruskal rank of a matrix is the largest $I \in \{0, \dots, r\}$ such that every set of $I$ rows is linearly independent.

For generic $A_1, \dots, A_q$, the row-wise tensor product has

$$\operatorname{rank}_K A = \operatorname{rank} A = \min(r, a):$$

there is a polynomial $Q$ in the entries of the $A_i$ that is nonzero at some tuple of matrices and such that $A$ has rank and Kruskal rank $\min(r, a)$ at every tuple where $Q$ does not vanish (Allman, Matias and Rhodes 2009, Lemma 13). The same holds for matrices whose rows all sum to one: $Q$ can be taken nonzero at some tuple of such matrices (the remark after the proof of Lemma 13).

## Depends on

- [Is Kruskal Rank](../../../Biology/phylogenetics/inference-and-comparison/identifiability-of-phylogenetic-tree-mixtures/identifiability-of-latent-structure-models/is-kruskal-rank.md)

## Sources

- E. S. Allman, C. Matias and J. A. Rhodes, Identifiability of parameters in latent structure models with many observed variables, Ann. Statist. 37 (2009), 3099–3132; arXiv:0809.5032, Section 8, the definition of the row-wise tensor product before Lemma 12, Lemma 13 and the paragraph after its proof. <https://arxiv.org/abs/0809.5032>
