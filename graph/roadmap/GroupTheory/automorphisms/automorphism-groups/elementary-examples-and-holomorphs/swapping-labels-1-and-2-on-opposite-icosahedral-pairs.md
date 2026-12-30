# Swapping labels 1 and 2 on opposite icosahedral pairs

Let $X=\{1,2,3,4,5,6\}$ and let $\mathcal P$ be the set of opposite pairs of antipodally labeled icosahedra with labels $X$. The permutation of $\mathcal P$ obtained by relabeling with $(12)$ is a product of three disjoint transpositions.

## Depends on

- [Antipodally labeled icosahedra](antipodally-labeled-icosahedra.md)
- [Opposite antipodally labeled icosahedra](opposite-antipodally-labeled-icosahedra.md)
- [Transposition](../../../permutation-groups/symmetric-groups/cycles-and-transpositions/transposition.md)

## Proof depends on

- [The twelve antipodally labeled icosahedra form six opposite pairs](six-opposite-icosahedral-pairs.md)

## Proof

For an antipodally labeled icosahedron $I$, form the graph on $X\setminus\{6\}$ whose edge $\{a,b\}$ is present exactly when $\{6,a,b\}$ is the label set of a face of $I$. By the cyclic order around a vertex labeled $6$ described in §1.3, these edges form a $5$-cycle on the five other labels. The antipodal vertex labeled $6$ gives the same edges because the antipodal map preserves the labels. Opposite icosahedra have disjoint sets of face triples, so their cycles are edge-disjoint. Each has five edges, so together they contain all ten edges on the five labels.

Relabeling by $(12)$ fixes label $6$ and acts on these cycles by swapping vertices $1$ and $2$. If it fixed an opposite pair, it would preserve the unordered pair of corresponding cycles. It cannot exchange them: the edge $\{1,2\}$ belongs to exactly one of the cycles and is fixed as a set. It also cannot preserve either cycle. Indeed, it fixes the three vertices $3,4,5$, and among any three vertices of a $5$-cycle two are adjacent. A symmetry of a cycle fixing two adjacent vertices fixes every vertex, by following successive neighbors around the cycle. This contradicts the swap of $1$ and $2$.

Thus no opposite pair is fixed. Relabeling twice is the identity, so the six opposite pairs form three orbits of size two, and the relabeling swaps the members of each orbit.

## Sources

- B. Howard, J. Millson, A. Snowden and R. Vakil, [*A description of the outer automorphism of S₆, and the invariants of six points in projective space*](https://arxiv.org/pdf/0710.5916v1), *Journal of Combinatorial Theory, Series A* 115 (2008), 1296–1303; linked arXiv version, §1.3, pp. 2–3 (opposite pairs and the pentagon obtained from the cyclic order around label $6$).
