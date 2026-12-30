# The right-angled Artin group of the complement of a planar graph embeds in a pure braid group

For a finite simple graph $\Lambda$, its *right-angled Artin group* $A(\Lambda)$ is the [Artin group](../artin-groups/artin-group.md) of the Coxeter matrix with entry $2$ for every pair of adjacent vertices and entry $\infty$ for every other pair of distinct vertices: its generators are the vertices of $\Lambda$, and two of these generators commute exactly when the vertices are adjacent. The *complement* $\Lambda^c$ of $\Lambda$ has the same vertices, two distinct vertices being adjacent in $\Lambda^c$ exactly when they are not adjacent in $\Lambda$. A finite simple graph is *planar* if it can be drawn in the plane so that its edges meet only at common endpoints.

**Lemma (Kim and Koberda, referring to Crisp and Wiest).** For every finite planar graph $\Gamma$ there is an $n$ such that $A(\Gamma^c)$ embeds in the [pure braid group](pure-braid-group.md) $P_n$: some group homomorphism $A(\Gamma^c) \to P_n$ is injective.

## Depends on

- [Artin group](../artin-groups/artin-group.md)
- [Pure braid group](pure-braid-group.md)

## Proof depends on

None.

## Expansion

A good expansion adds pages for the three results that the source's proof uses (p. 9): the isomorphism of $P_{n-1}$ with the product of $\mathbb{Z}$ and the group of orientation-preserving homeomorphisms of the $n$-punctured sphere that fix each puncture, taken up to isotopy (its pure mapping class group), which it cites from Clay, Leininger and Margalit; pseudo-Anosov mapping classes supported on the disks of a configuration of disks in the punctured sphere; and the theorem of Clay, Leininger and Mangahas that large enough powers of such mapping classes generate a copy of the right-angled Artin group, embedded quasi-isometrically.

## Remarks

The source's claims beyond the statement above. The embedding can be chosen quasi-isometric for word metrics (Lemma 13, p. 9).

## Sources

- S.-H. Kim and T. Koberda, *Anti-trees and right-angled Artin subgroups of braid groups*, Geometry & Topology 19(6) (2015), 3289–3306, doi:10.2140/gt.2015.19.3289 (not read; unverified), read as arXiv:1312.6465v4, <https://arxiv.org/abs/1312.6465v4>: Lemma 13 and its proof, p. 9. The lemma is credited there to its reference [18]: J. Crisp and B. Wiest, *Quasi-isometrically embedded subgroups of braid and diffeomorphism groups*, Trans. Amer. Math. Soc. 359(11) (2007), 5485–5503 (not read; unverified). The proof uses its references [14], Theorem 8: M. Clay, C. J. Leininger and D. Margalit, *Abstract commensurators of right-angled Artin groups and mapping class groups*, Math. Res. Lett. 21(3) (2014), 461–467 (not read; unverified), and [15], Theorem 1.1: M. T. Clay, C. J. Leininger and J. Mangahas, *The geometry of right-angled Artin subgroups of mapping class groups*, Groups Geom. Dyn. 6(2) (2012), 249–278 (not read; unverified). The source writes $G(\Gamma)$ for the right-angled Artin group in which two generators commute exactly when their vertices are not adjacent, so that $G(\Gamma) = A(\Gamma^c)$. It states the lemma for planar graphs, with an embedding that is quasi-isometric; the page states it for finite planar graphs and states the injectivity.
