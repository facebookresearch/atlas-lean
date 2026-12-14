# Unbounded sums of successive facet-normal angles

For every real number $B>0$, there exist a convex polytope $K\subseteq\mathbb R^3$ and a shortest path $P$ on $\partial K$ whose endpoints and non-smooth points, in order along $P$, are $z_0,\ldots,z_n$, each segment $[z_{i-1},z_i]$ lying in a facet $F_i$ of $K$, such that the following sum exceeds $B$.

For $1\leq i\leq n$, let $u_i$ be an outward normal of $F_i$. For $1\leq i<n$, let $\gamma_i$ be the angle between $u_i$ and $u_{i+1}$. Then

$$
\sum_{i=1}^{n-1}\gamma_i>B.
$$

Here a convex polytope is the convex hull of a finite set, a facet is a face of dimension two, and shortest means that the length of $P$ equals the induced length distance on $\partial K$ between its endpoints.

## Expansion

- State and source the facetwise straight subdivision of the shortest paths used by the construction. Sections 2 and 4 use this description without stating it as a separate result.
- Decompose the construction invoked in Remark 3 into separately stated, sourced prerequisites.

## Depends on

- [Convex polytope](../../discrete-geometry/part-01/platonic-solids-and-regular-polytopes/convex-polytope.md)
- [Faces of a convex polytope](../../../Combinatorics/polytopes-simplicial-complexes/faces-of-convex-polytopes/faces.md)
- [Induced length distance](../../metric-geometry/geodesics-in-metric-spaces/induced-length-metric-and-length-spaces/induced-length-edist.md)
- [A distance-realising segment in a metric space](../../metric-geometry/geodesics-in-metric-spaces/is-geodesic-segment.md)
- [Real three-space with the Euclidean norm](../../../Analysis/function-spaces/radial-sobolev-embedding/rn.md)

## Proof depends on

No separate proof prerequisites are stated in Remark 3.

## Sources

- I. Bárány, K. Kuperberg and T. Zamfirescu, *Total curvature and spiralling shortest paths*, Discrete Comput. Geom. 30 (2003), 167–176, [doi:10.1007/s00454-003-0001-z](https://doi.org/10.1007/s00454-003-0001-z). Passage locator: [arXiv:math/0301338](https://arxiv.org/pdf/math/0301338), §4, Remark 3, PDF p. 8, the unbounded sum of angles between successive outward facet normals; §2, PDF p. 2, for the normals of the facets containing consecutive segments.

> Here γi is
> the angle between the outer normals of the facets containing the segments [zi−1 , zi ] and [zi , zi+1 ].
> We mention that our construction has the same property.
