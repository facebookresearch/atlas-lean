# A shortest path on a convex polyhedron can turn more than a full turn

Shortest paths on convex polyhedra in space can bend by more than one full revolution.

**Theorem (Bárány, Kuperberg and Zamfirescu).** There are a bounded [convex polyhedron](../../../Analysis/ordinary-differential-equations/stability-and-bifurcation/lyapunov-s-direct-method/polyhedron.md) $M \subset \mathbb R^3$, an intersection of finitely many closed half-spaces with nonempty interior, and two points $x, y$ of its boundary $\partial M$ such that, for the [induced length distance](../../metric-geometry/geodesics-in-metric-spaces/induced-length-metric-and-length-spaces/induced-length-edist.md) on $\partial M$, exactly one shortest path, a [geodesic segment](../../metric-geometry/geodesics-in-metric-spaces/is-geodesic-segment.md), joins $x$ to $y$, and the [turn](../../differential-geometry/curves-and-surfaces/plane-and-space-curves/total-bending/polygonal-samples.md) of that shortest path is greater than $2\pi$. The shortest path is a polygonal line, so its turn adds up the exterior angles at its interior vertices; no angle is counted at $x$ or $y$.

## Remarks

The source's claims beyond the statement above.

- For shortest paths along the boundary of a convex polygon in the plane, the turn is sharply bounded by $2\pi$; a triangle with one angle very close to $\pi$, with the two points on the sides adjacent to that angle and near the two acute vertices, is a simple example (§1, p. 2). The source states this without proof.
- If a convex polytope $Q$, a bounded convex polyhedron, satisfies $rB \subseteq Q \subseteq B$ for the closed unit ball $B$ and some $r \gt 0$, then every shortest path on its boundary has turn less than $4\pi^2 / r^2$ (Theorem 1, p. 2).
- For every integer $n$ there are a convex polytope and a shortest path on its boundary that winds around the line through its endpoints at least $n$ times (Theorem 3, p. 6, with the spiralling number defined on p. 1).
- Along shortest paths on boundaries of convex polytopes, the sum of the angles between the outer normals of consecutive faces crossed is unbounded: the source cites an example of J. Pach and says, without proof, that its own spiralling polytopes share this property (Remark 3, p. 8).

## Depends on

- [Polyhedron of finitely many linear inequalities](../../../Analysis/ordinary-differential-equations/stability-and-bifurcation/lyapunov-s-direct-method/polyhedron.md)
- [Measuring bend by sampling a traversal](../../differential-geometry/curves-and-surfaces/plane-and-space-curves/total-bending/polygonal-samples.md)
- [Induced length distance](../../metric-geometry/geodesics-in-metric-spaces/induced-length-metric-and-length-spaces/induced-length-edist.md)
- [Geodesic segment](../../metric-geometry/geodesics-in-metric-spaces/is-geodesic-segment.md)

## Proof depends on

None.

## Expansion

A good expansion adds pages for the steps of the source's construction, with their locators: the convex body over two parabolas and the uniqueness of its shortest path (Lemma 2 and Remark 1, p. 4); the slab and its slanted version, with the turn of their shortest path (Lemma 3 and Remark 2, pp. 4–5); the attached cones and the turn they produce (Lemma 4, pp. 5–6); and the doubled body with its polyhedral approximation (p. 6).

## Sources

- I. Bárány, K. Kuperberg and T. Zamfirescu, *Total curvature and spiralling shortest paths*, Discrete & Computational Geometry 30 (2003), 167–176 (not read; unverified); read in arXiv:math/0301338v1, <https://arxiv.org/abs/math/0301338v1>: §3, Theorem 2, p. 6, with the construction on pp. 3–6; §1, turn of polygonal paths and the planar bound, pp. 1–2; §2, shortest paths on a polytope as polygonal paths, Theorem 1, p. 2; §4, Theorem 3, p. 6, and Remark 3, p. 8.
