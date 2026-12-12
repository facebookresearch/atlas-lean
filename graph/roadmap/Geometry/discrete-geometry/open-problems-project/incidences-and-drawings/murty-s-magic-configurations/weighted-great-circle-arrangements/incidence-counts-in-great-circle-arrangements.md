# Incidence counts in a spherical great-circle arrangement

The cells of an arrangement of great circles are counted by the multiplicities of its vertices and the sizes of its faces.

Let $\mathcal C$ be a finite set of at least two distinct great circles on a sphere, not all through one antipodal pair of points, with the vertices, edges and faces of [spherical great-circle arrangements](great-circle-arrangements.md). Such an arrangement has at least four vertices. Write $v$, $e$ and $f$ for their numbers, and for $k \ge 2$ let $t_k$ be the number of vertices through which exactly $k$ circles pass and $f_k$ the number of faces of size $k$.

**Lemma.** The arrangement satisfies

$$
\sum_{k\ge2} t_k = v, \qquad \sum_{k\ge2} k\,t_k = e, \qquad \sum_{k\ge2} f_k = f, \qquad \sum_{k\ge2} k\,f_k = 2e .
$$

## Proof sketch

Identifying antipodal points carries the arrangement to an arrangement of lines in the projective plane, each cell of which has exactly two preimages on the sphere, so the counts below are twice the projective ones and follow from the same local picture.

A vertex through which $k$ circles pass is an endpoint of $2k$ edges, since each of the $k$ circles leaves it in two directions and consecutive vertices along a circle bound an edge; every edge has two endpoints, so counting the pairs of a vertex and an edge ending there gives $\sum_k 2k\,t_k = 2e$. Each face of size $k$ has $k$ boundary edges counted from its side, and each edge borders two faces, which gives $\sum_k k\,f_k = 2e$; this is the [face-side count for a spherical drawing](face-side-count-for-spherical-drawings.md) applied to the arrangement, which has no face bounded by one edge and no edge with the same face on both sides once the circles do not all pass through one antipodal pair. The first and third identities only sort the vertices and the faces by multiplicity and size.

## Depends on

- [Spherical great-circle arrangements](great-circle-arrangements.md)

## Proof depends on

- [Face-side count for a spherical drawing](face-side-count-for-spherical-drawings.md)

## Sources

- S. Felsner, [*Geometric Graphs and Arrangements*](https://page.math.tu-berlin.de/~felsner/Buch/gga-book.pdf), Vieweg, 2004 (author's copy), §5.1 (pp. 70–71), where the projective plane is the sphere with antipodal points identified and its lines are the great circles, and §5.2 (p. 73): the statistics $t_j$ and $p_k$ of a projective arrangement and the counts $\sum_j t_j = f_0$, $\sum_k p_k = f_2$, $\sum_k k\,p_k = 2f_1$ and $\sum_j j\,t_j = f_1$, with the sentence "A vertex where $j$ lines cross is incident to $2j$ edges and every edge is incident to two vertices".
