# Incidence counts in a spherical great-circle arrangement

The cells of an arrangement of great circles are counted by the multiplicities of its vertices and the sizes of its faces.

Let $\mathcal C$ be a finite set of at least two distinct great circles on a sphere, with the vertices, edges and faces of [spherical great-circle arrangements](great-circle-arrangements.md). Write $v$, $e$ and $f$ for their numbers, and for $k \ge 2$ let $t_k$ be the number of vertices through which exactly $k$ circles pass and $f_k$ the number of faces of size $k$.

**Lemma.** The arrangement satisfies

$$
\sum_{k\ge2} t_k = v, \qquad \sum_{k\ge2} k\,t_k = e, \qquad \sum_{k\ge2} f_k = f, \qquad \sum_{k\ge2} k\,f_k = 2e .
$$

## Proof sketch

A vertex through which $k$ circles pass is an endpoint of $2k$ edges, since each of the $k$ circles leaves it in two directions and consecutive vertices along a circle bound an edge; every edge has two endpoints, so counting the pairs of a vertex and an edge ending there gives $\sum_k 2k\,t_k = 2e$. Each face of size $k$ has $k$ boundary edges counted from its side, and each edge borders two faces, which gives $\sum_k k\,f_k = 2e$; this is the [face-side count for a spherical drawing](face-side-count-for-spherical-drawings.md) applied to the arrangement, whose faces have no edge on both sides once there are two distinct circles. The first and third identities only sort the vertices and the faces by multiplicity and size.

## Remarks

Felsner states the same four counts for an arrangement of lines in the projective plane, where the local picture at a vertex and along an edge is the one used here. A sphere arrangement is the double cover of a projective one, with two preimages of every cell, so the identities hold on the sphere with the same proof.

## Depends on

- [Spherical great-circle arrangements](great-circle-arrangements.md)

## Proof depends on

- [Face-side count for a spherical drawing](face-side-count-for-spherical-drawings.md)

## Sources

- S. Felsner, [*Geometric Graphs and Arrangements*](https://page.math.tu-berlin.de/~felsner/Buch/gga-book.pdf), Vieweg, 2004 (author's copy), §5.2 (p. 73): the statistics $t_j$ and $p_k$ of a projective arrangement and the counts $\sum_j t_j = f_0$, $\sum_k p_k = f_2$, $\sum_k k\,p_k = 2f_1$ and $\sum_j j\,t_j = f_1$, with the sentence "A vertex where $j$ lines cross is incident to $2j$ edges and every edge is incident to two vertices".
