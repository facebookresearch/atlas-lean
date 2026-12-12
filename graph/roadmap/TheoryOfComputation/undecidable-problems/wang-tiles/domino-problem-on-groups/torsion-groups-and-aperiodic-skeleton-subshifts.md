# A finitely generated group is a torsion group exactly when its skeleton subshift is aperiodic

**Proposition.** Let $G$ be a group with a finite generating set $S$. Then $G$ is a torsion group if and only if the [skeleton subshift](skeleton-subshift-of-a-finitely-generated-group.md) $X_{G,S}$ is aperiodic.

An element $g\in G$ *has torsion* if $g^{n}=1_G$ for some $n\ge1$, and is *torsion-free* otherwise; $G$ is a *torsion group* if each of its elements has torsion. A configuration $x$ of a subshift is *periodic* if $\sigma^{k}(x)=x$ for some $k\in\mathbb Z\setminus\{0\}$, and a subshift is *aperiodic* if it contains no periodic configuration. An empty subshift is aperiodic, so the statement covers a finite $G$, for which $X_{G,S}$ is empty.

## Depends on

- [Group](../../../../GroupTheory/group-basics/group.md)
- [The skeleton subshift of a finitely generated group](skeleton-subshift-of-a-finitely-generated-group.md)

## Proof depends on

None.

## Expansion

If $G$ is not a torsion group, let $g$ be a torsion-free element of smallest word length and $w$ a geodesic representing it; $w$ is cyclically reduced, since a cyclic reduction of $w$ would represent a shorter torsion-free element. The source proves by induction on $n$ that $w^{n}$ contains no nonempty factor evaluating to $1_G$, so the periodic configuration $w^{\infty}$ lies in $X_{G,S}$. Conversely, a periodic configuration of $X_{G,S}$ repeats a word $w$, and no power $\overline{w}^{\,n}=\overline{w^{n}}$ is trivial because $w^{n}$ is a factor of that configuration, so $\overline{w}$ is torsion-free and $G$ is not a torsion group.

## Sources

- Nathalie Aubrun and Nicolas Bitar, "Domino Snake Problems on Groups", in *Fundamentals of Computation Theory (FCT 2023)*, Lecture Notes in Computer Science 14292, Springer, 2023, pp. 46–59, doi:[10.1007/978-3-031-43587-4_4](https://doi.org/10.1007/978-3-031-43587-4_4); read in arXiv:2307.12655v1 ([arXiv](https://arxiv.org/abs/2307.12655v1)), whose numbering is used: Section 6, Proposition 9, with its proof in Appendix A; Section 2.1 for periodic configurations and aperiodic subshifts and Section 2.2 for torsion.
