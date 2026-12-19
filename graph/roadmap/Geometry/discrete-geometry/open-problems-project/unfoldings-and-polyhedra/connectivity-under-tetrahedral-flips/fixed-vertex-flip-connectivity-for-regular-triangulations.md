# Fixed-vertex flip connectivity for regular triangulations

Let $A\subset\mathbb R^d$ be a nonempty finite point configuration. The graph of regular triangulations of $A$ whose vertex set is exactly $A$, with adjacency given by a geometric bistellar flip, is connected.

Here a triangulation of $A$ is a finite set of affinely independent subsets of $A$, each with one more element than the dimension of the affine span of $A$, whose convex hulls cover the convex hull of $A$ and pairwise meet in the convex hull of their common points. It is regular when, for some function $\omega:\mathbb R^d\to\mathbb R$, its cells are exactly the maximal subsets $\sigma\subseteq A$ for which some affine function lies below $\omega$ on $A$ with equality on $A$ exactly at the points of $\sigma$. Two triangulations are adjacent when one is obtained from the other by a geometric bistellar flip: there are a circuit $Z\subseteq A$ (an affinely dependent set whose proper subsets are affinely independent), split into disjoint nonempty parts $Z_+$ and $Z_-$ whose convex hulls meet, and a nonempty set $L$ of subsets of $A$ disjoint from $Z$, such that the cells of the first triangulation that are not cells of the second are exactly the sets $(Z\setminus\{z\})\cup l$ with $z\in Z_-$ and $l\in L$, and the cells of the second that are not cells of the first are exactly those with $z\in Z_+$ and $l\in L$.

## Remarks

The restriction to regular triangulations is essential to the scope of the theorem. It does not answer either of the [questions about the full three-dimensional flip graph](full-tetrahedral-flip-graph/README.md).

## Sources

- Lionel Pournin and Thomas M. Liebling, [“Constrained paths in the flip-graph of regular triangulations”](https://doi.org/10.1016/j.comgeo.2006.07.001), *Computational Geometry* 37 (2007), no. 2, 134–140, Section 2 (definitions) and Section 3 (Theorem 8 and Corollary 9). [Accepted article](https://infoscience.epfl.ch/server/api/core/bitstreams/ee443798-e42a-4e03-b317-9c7bc7d252a5/content).
