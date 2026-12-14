# A unique shortest polyhedral path with total curvature above two pi

There exist a convex polyhedron $M\subseteq\mathbb R^3$, the set of solutions of finitely many linear inequalities, and two points $x,y\in\partial M$ such that there is a unique shortest path $P$ joining $x$ to $y$ on $\partial M$ and

$$
\operatorname{TotCurv}P>2\pi.
$$

Here shortest means that the length of $P$ equals the induced length distance between $x$ and $y$ on $\partial M$, and $\operatorname{TotCurv}$ is ambient total curvature defined by inscribed polygonal lines.

## Expansion

- State and source the facetwise straight subdivision of the shortest paths used in the construction. Section 2 uses consecutive straight segments and their facet normals without stating this fact as a separate result.
- Decompose the construction proving Theorem 2 into separately stated, sourced prerequisites.

## Depends on

- [Polyhedron of finitely many linear inequalities](../../../Analysis/ordinary-differential-equations/lyapunov-s-direct-method/polyhedron.md)
- [Total curvature by inscribed polygonal lines](polygonal-total-curvature.md)
- [Induced length distance](../../metric-geometry/geodesics-in-metric-spaces/induced-length-metric-and-length-spaces/induced-length-edist.md)
- [A distance-realising segment in a metric space](../../metric-geometry/geodesics-in-metric-spaces/is-geodesic-segment.md)
- [Real three-space with the Euclidean norm](../../../Analysis/function-spaces/radial-sobolev-embedding/rn.md)

## Proof depends on

- [Total curvature of a polygonal line](polygonal-total-curvature-sum.md)

## Sources

- I. Bárány, K. Kuperberg and T. Zamfirescu, *Total curvature and spiralling shortest paths*, Discrete Comput. Geom. 30 (2003), 167–176, [doi:10.1007/s00454-003-0001-z](https://doi.org/10.1007/s00454-003-0001-z). Passage locator: [arXiv:math/0301338](https://arxiv.org/pdf/math/0301338), §3, Theorem 2, PDF p. 6; §2, PDF p. 2, for polygonal shortest-path total curvature:

> Theorem 2. There exist a convex polyhedron M ⊂ R3 with two points x and y on the boundary
> of M such that the total curvature of the (unique) shortest path joining x and y exceeds 2π.
