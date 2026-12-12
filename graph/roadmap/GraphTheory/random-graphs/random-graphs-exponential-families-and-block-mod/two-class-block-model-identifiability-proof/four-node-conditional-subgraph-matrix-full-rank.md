# The four-node conditional subgraph matrix of the two-class block model has full row rank

Take two node classes and symmetric connection probabilities $p_{11}, p_{12} = p_{21}, p_{22} \in [0, 1]$, with $q_{ij} = 1 - p_{ij}$. On four nodes $v_1, \dots, v_4$, let $A$ be the $16 \times 64$ matrix with rows indexed by the class assignments $I = (i_1, \dots, i_4) \in \{1, 2\}^4$ and columns by the subgraphs $G$ of the complete graph $K_4$, whose $(I, G)$ entry is the probability of observing exactly the edges of $G$ given the assignment $I$, with edges independent:

$$A(I, G) = \prod_{1 \le k < l \le 4} p_{i_k i_l}^{e_{kl}}\, q_{i_k i_l}^{1 - e_{kl}},$$

where $e_{kl} \in \{0, 1\}$ records whether the edge $v_k v_l$ lies in $G$. If $p_{11}$, $p_{12}$ and $p_{22}$ are distinct, then $A$ has full row rank $16$ (Allman, Matias and Rhodes 2009, Lemma 15).

## Depends on

- [Edge factor of a block-model labeling](../sbm-edge-weight.md): the entry $A(I, G)$ is the edge factor of the labeling $I$ at $G$

## Remarks

The source's claims beyond the statement above. Complete graphs on fewer than four nodes do not give a matrix of full row rank (Section 8, the paragraph after Lemma 15). The source establishes Lemma 15 by a rank computation with symbolic algebra software and writes out no proof (same paragraph).

## Sources

- E. S. Allman, C. Matias and J. A. Rhodes, Identifiability of parameters in latent structure models with many observed variables, Ann. Statist. 37 (2009), 3099–3132; arXiv:0809.5032, Section 8, proof of Theorem 7, the matrix $A$ and Lemma 15. <https://arxiv.org/abs/0809.5032>
