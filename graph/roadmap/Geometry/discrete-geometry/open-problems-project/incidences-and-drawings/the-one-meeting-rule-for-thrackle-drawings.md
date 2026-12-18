# The one-meeting rule for thrackle drawings

In a plane drawing of a finite simple graph, the vertices are distinct points. Each edge is represented by a simple arc between its endpoints, passing through no other vertex. In the smooth-arc convention of The Open Problems Project, a drawing is a *thrackle* if every pair of distinct edge arcs meets at exactly one point and has distinct tangent lines there.

For edges sharing a vertex, their one meeting is already accounted for: they cannot cross again in their interiors. For edges with no common endpoint, the one meeting must be a proper crossing of their interiors. Merely touching tangentially does not count. Replacing “exactly once” by “an odd number of times” would allow drawings excluded by this definition.

## Depends on

- [Plane arc](../../../../GraphTheory/planar-graphs-and-minors/graph-drawing-and-crossing-numbers/crossing-numbers-of-graphs/hill-conjecture-for-complete-graph-crossing-numb/plane-arc.md): each edge runs along a simple arc. The smoothness and tangent conditions constrain how those arcs meet.

A finite simple graph specifies which pairs of vertices are joined. Its edge arcs belong to the drawing, not to the abstract graph.

## Proof depends on

This is a condition on a given drawing. The distinction between incident and nonincident edges follows by counting their meetings, including endpoints.

## Sources

- [Simple graph](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Combinatorics/SimpleGraph/Basic.lean#L93 "SimpleGraph"), for the underlying undirected graph, not its drawing.
- [The Open Problems Project, problem 30](https://topp.openproblem.net/p30), “Thrackles,” for the smooth-arc and distinct-tangent convention.
- R. Fulek and J. Pach, [*Thrackles: An Improved Upper Bound*](https://doi.org/10.1007/978-3-319-73915-1_14), introduction, for the topological drawing convention and the distinction from generalized thrackles.
