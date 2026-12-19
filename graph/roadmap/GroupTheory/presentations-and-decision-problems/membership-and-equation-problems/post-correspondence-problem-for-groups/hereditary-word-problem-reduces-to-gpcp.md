# The hereditary word problem of a finitely generated group reduces in polynomial time to its generalized Post correspondence problem

Let $G$ be a group with a finite generating set $A$. The *hereditary word problem* $\mathrm{HWP}(G)$ asks, given a finite set $R$ of words over $A \cup A^{-1}$ and a word $w$, whether $w$ represents an element of the normal closure $\langle R \rangle^G$ of $R$ in $G$, that is, whether $w = 1$ in $G / \langle R \rangle^G$. Then $\mathrm{HWP}(G)$ reduces in polynomial time to the [generalized Post correspondence problem](generalized-post-correspondence-problem-for-a-group.md) $\mathrm{GPCP}(G)$: from $R$ and $w$ one computes an instance of $\mathrm{GPCP}(G)$ with $2|A| + 2|R|$ pairs and constants $a_1 = w$ and $b_1 = a_2 = b_2 = 1$ that has a solution if and only if $w \in \langle R \rangle^G$.

## Depends on

- [Generalized Post correspondence problem for a group](generalized-post-correspondence-problem-for-a-group.md)

## Proof depends on

None.

## Expansion

- Prove that for the set $D_R$ of the pairs $(a, a^{-1})$ and $(a^{-1}, a)$ for $a \in A$ and $(r, 1)$ and $(r^{-1}, 1)$ for $r \in R$, a word $w$ is trivial in $G / \langle R \rangle^G$ if and only if there are pairs $(u_1, v_1), \ldots, (u_k, v_k) \in D_R$ with $v_k (\cdots (v_1 w u_1) \cdots) u_k = 1$ in $G$ (Myasnikov, Nikolaev and Ushakov, 2013, arXiv:1310.5246v2, proof of Proposition 4.1, Claim 1).
- Prove that the instance $\{(u, v^{-1}) : (u, v) \in D_R\}$ with constants $a_1 = w$ and $b_1 = a_2 = b_2 = 1$ has a solution of $\mathrm{GPCP}(G)$ if and only if $v_k (\cdots (v_1 w u_1) \cdots) u_k = 1$ in $G$ for some pairs $(u_i, v_i) \in D_R$ (Myasnikov, Nikolaev and Ushakov, 2013, arXiv:1310.5246v2, proof of Proposition 4.1, Claim 2).

## Sources

- A. Myasnikov, A. Nikolaev and A. Ushakov, "The Post correspondence problem in groups", Journal of Group Theory 17 (2014), no. 6, 991–1008, <https://doi.org/10.1515/jgth-2014-0022>; read in arXiv:1310.5246v2: Section 4, Proposition 4.1 and its proof.
- arXiv:1310.5246v2 (2013), read; published as A. Myasnikov, A. Nikolaev and A. Ushakov, *The Post correspondence problem in groups*, Journal of Group Theory 17(6) (2014), 991–1008. The step locators follow the arXiv version.
