# Snake problems are undecidable for a group with a central element of infinite order and a non-torsion quotient

**Proposition.** Let $G$ be a group with a finite generating set $S$, let $g\in G$ have infinite order and lie in the center of $G$, and suppose the quotient $G/\langle g\rangle$, which is defined because a central subgroup is normal, is not a torsion group, that is, some element of it has no power equal to the identity. Then the infinite snake problem and the ouroboros problem for $(G,S\cup\{g\})$, in the sense of [domino snake problems](domino-snake-problems-on-groups.md), are undecidable.

## Depends on

- [Domino snake problems on finitely generated groups](domino-snake-problems-on-groups.md)
- [Decidability by multi-stack machines](../../../computability/decidable-and-recognizable-predicates/tm2-decidable.md)
- [Group](../../../../GroupTheory/group-basics/group.md)
- [Center of a group](../../../../GroupTheory/group-basics/group-center.md)
- [Quotient group by a normal subgroup](../../../../GroupTheory/group-basics/quotient-group.md)
- [Order of an element of a group](../../../../GroupTheory/orders-and-spectra/element-orders/order-of-an-element.md)

## Proof depends on

- [A finitely generated group is a torsion group exactly when its skeleton subshift is aperiodic](torsion-groups-and-aperiodic-skeleton-subshifts.md)
- [Snake problems on ℤ^d are undecidable for every generating set](snake-problems-on-z-d-are-undecidable.md)

## Expansion

A *snake embedding* of $(H,T)$ into $(G,S)$ is a map $H\to G$ computed on words over $T\cup T^{-1}$ by an invertible-reversible transducer, such that two words have equal images in $G$ exactly when they are equal in $H$; such an embedding reduces the infinite snake and ouroboros problems of $(H,T)$ to those of $(G,S)$. The source builds one from $\mathbb Z^{2}=\langle a,b\mid [a,b]\rangle$ with its standard generators into $(G,S\cup\{g\})$. Because $G/\langle g\rangle$ is not a torsion group, its skeleton subshift has a periodic configuration $w^{\infty}$, so no nonempty factor of $w^{\infty}$ evaluates in $G$ to a power of $g$. The Mealy automaton with states $q_0,\dots,q_{m-1}$ for $m=|w|$, transitions $\delta(q_i,a)=q_i$ and $\delta(q_i,b)=q_{i+1\bmod m}$ and outputs $\eta(q_i,a)=g$ and $\eta(q_i,b)=w_i$ sends $a^{k}b^{l}$ to $g^{k}w^{\infty}_{[0,l-1]}$; centrality of $g$ makes this well defined on the normal form of $\mathbb Z^{2}$, and the two copies of $\mathbb Z$, namely $\langle g\rangle$ and the one $w^{\infty}$ traces, meet trivially, which gives injectivity. The undecidability then transfers from $\mathbb Z^{2}$ with its standard generators, where the infinite snake problem is $\Pi^0_1$-complete and the ouroboros problem is $\Sigma^0_1$-complete.

A complete expansion links three further pages: one for the snake embedding of $\mathbb Z^{2}$ this paragraph describes, the source's Lemma 2, and two from the source's Section 5, which belongs to the neighbouring node on $\mathbb Z^d$, for the definition of a snake embedding (Definitions 7 and 8) and for the many-one reductions it gives (Proposition 7).

## Sources

- Nathalie Aubrun and Nicolas Bitar, "Domino Snake Problems on Groups", in *Fundamentals of Computation Theory (FCT 2023)*, Lecture Notes in Computer Science 14292, Springer, 2023, pp. 46–59, doi:[10.1007/978-3-031-43587-4_4](https://doi.org/10.1007/978-3-031-43587-4_4); read in arXiv:2307.12655v1 ([arXiv](https://arxiv.org/abs/2307.12655v1)), whose numbering is used: Section 6, Proposition 10, with Lemma 2 and its proof in Appendix A; Section 5 (Definitions 7 and 8 and Proposition 7) for snake embeddings and the reduction, and Theorem 1 in Section 3 for $\mathbb Z^{2}$.
