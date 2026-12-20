# Face-label triples are determined by the neighbor cycle

Let $I$ be an antipodal labeling class of a fixed regular icosahedron with label set $X=\{1,2,3,4,5,6\}$. Put $Y=X\setminus\{6\}$, let $C(I)$ be its neighbor cycle on $Y$, and let $F(I)$ be the set of unordered label triples on the faces of $I$. For every three-element subset $T$ of $X$:

- If $6\in T$, then $T\in F(I)$ if and only if $T\setminus\{6\}$ is an edge of $C(I)$.
- If $T\subseteq Y$, then $T\in F(I)$ if and only if $Y\setminus T$ is not an edge of $C(I)$.

In particular, exactly one of $T$ and $X\setminus T$ belongs to $F(I)$, and $F(I)$ has ten elements.

## Depends on

- [Antipodally labeled icosahedra](antipodally-labeled-icosahedra.md)
- [Neighbor cycles classify antipodally labeled icosahedra](icosahedral-neighbor-cycle-bijection.md)

## Proof depends on

- [A cyclic vertex model of the regular icosahedron](icosahedral-cyclic-vertex-model.md)

## Proof

Identify the solid by a similarity with the cyclic vertex model. Choose a vertex $p$ labeled $6$, index its neighbors as $u_i$ for $i\in\mathbb Z/5\mathbb Z$ as in that model, and write $a_i$ for the common label of $u_i$ and $-u_i$. Antipodal vertices do not share an edge, so the three labels of each face are distinct. By the model's face test, the faces through $p$ are exactly those with vertices $p,u_i,u_{i+1}$; the faces through $-p$ are their antipodal images and give the same label triples. This gives the first criterion.

The vertices other than $p,-p$ form two rings, one of the $u_i$ and one of the $-u_i$. The edge graph on each ring is a five-cycle, so no face lies entirely in one ring. Up to taking antipodes, a face that avoids $p,-p$ must have two consecutive vertices $u_i,u_{i+1}$ in the first ring and a third vertex $-u_j$ in the other. By the inner-product table, $-u_j$ is adjacent to both exactly when $j$ differs by $2$ or $-2$ from both $i$ and $i+1$. The unique such index is $j=i+3$. Conversely, the face test gives a face for each such triple. Its labels are $a_i,a_{i+1},a_{i+3}$, leaving out the pair $\{a_{i+2},a_{i+4}\}$. As $i$ varies, these omitted pairs are exactly the five nonedges of $C(I)$ among pairs in $Y$. This gives the second criterion.

In a complementary pair of triples, the one containing $6$ is a face-label triple precisely when the other one is not, by the two criteria. The twenty possible triples split into ten such pairs, proving the count.

## Sources

- B. Howard, J. Millson, A. Snowden and R. Vakil, [*A description of the outer automorphism of $S_6$, and the invariants of six points in projective space*](https://arxiv.org/pdf/0710.5916v1), *Journal of Combinatorial Theory, Series A* 115 (2008), 1296–1303; §1.3, p. 2 of the linked 2007 preprint, gives the face-triple count and the icosahedral correspondence with the triangle coloring of §1.2 on the same page.

## Remarks

The linked 2007 preprint is an earlier version of the 2008 journal article. The face computation above makes explicit how the neighbor cycle determines both types of triples.
