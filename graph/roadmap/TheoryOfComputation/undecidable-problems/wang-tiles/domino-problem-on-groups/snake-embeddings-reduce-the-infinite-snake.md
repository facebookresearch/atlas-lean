# Snake embeddings reduce the infinite snake problem

A snake embedding of one finitely generated group into another turns every tileset graph of the first group into one of the second that admits a bi-infinite snake exactly when the original does.

**Theorem.** Let $G$ and $H$ be groups with finite generating sets $S$ and $T$, and suppose that there is a [snake embedding](snake-embeddings.md) of $(G,S)$ into $(H,T)$. Then the infinite snake problem for $(G,S)$, in the sense of [domino snake problems](domino-snake-problems-on-groups.md), many-one reduces to the infinite snake problem for $(H,T)$: there is a computable map $\Gamma\mapsto\tilde\Gamma$ from tileset graphs for $(G,S)$ to tileset graphs for $(H,T)$ such that $\Gamma$ admits a bi-infinite snake if and only if $\tilde\Gamma$ does.

## Remarks

The source's claims beyond the statement above. Proposition 7 states the reduction for the ouroboros problem too: "the infinite snake (resp. ouroboros) problem on (G, S) many-one reduces to the infinite snake (resp. ouroboros) problem on (H, T)" (Proposition 7). Its proof in Appendix A of the arXiv version records the transducer's state in the tiles of the image snake, and does not show that this state comes back to its starting value along an ouroboros.

## Depends on

- [Snake embeddings between finitely generated groups](snake-embeddings.md)
- [Domino snake problems on finitely generated groups](domino-snake-problems-on-groups.md)
- [Decidability by multi-stack machines](../../../computability/decidable-and-recognizable-predicates/tm2-decidable.md)

## Proof depends on

None.

## Expansion

Let $\mathcal M=(Q,S,T,q_0,\delta,\eta)$ be the transducer of the embedding $\phi$ and $\Gamma=(A,B)$ a tileset graph for $(G,S)$. The tileset graph $\tilde\Gamma$ has the tiles $A\times Q$, and an edge from $(a,q)$ to $(a',q')$ labeled $t$ whenever $(a,a',s)$ is an edge of $\Gamma$, $\delta(q,s)=q'$ and $\eta(q,s)=t$ for some $s\in S\cup S^{-1}$; it is computable from $\Gamma$. A $\Gamma$-snake $(\omega,\zeta)$ gives the $\tilde\Gamma$-snake whose skeleton is $\phi\circ\omega$ and whose scales pair $\zeta(i)$ with the state reached after reading the steps of $\omega$; the skeleton stays injective because $\phi$ is. Conversely, from a bi-infinite $\tilde\Gamma$-snake, the inverses of the injective maps $\eta(q,\cdot)$ read off a skeleton in $G$ whose image under $\phi$ is a translate of the given one, so that it is injective too, and the first components of the scales give a $\Gamma$-snake.

## Sources

- Nathalie Aubrun and Nicolas Bitar, "Domino Snake Problems on Groups", in *Fundamentals of Computation Theory (FCT 2023)*, Lecture Notes in Computer Science 14292, Springer, 2023, pp. 46–59, doi:[10.1007/978-3-031-43587-4_4](https://doi.org/10.1007/978-3-031-43587-4_4); read in arXiv:2307.12655v1 ([arXiv](https://arxiv.org/abs/2307.12655v1)), whose numbering is used: Section 5 (Snake Embeddings), Proposition 7, with its proof in Appendix A.
