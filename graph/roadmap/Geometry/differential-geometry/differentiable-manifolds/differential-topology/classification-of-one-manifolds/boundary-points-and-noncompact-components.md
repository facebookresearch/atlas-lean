# Boundary points and noncompact components of smooth one-manifolds

A connected noncompact smooth one-manifold with a boundary point is diffeomorphic to the closed ray $[0,\infty)$. It has just one boundary point, not two. Here the manifold is Hausdorff and second countable, and boundary means ordinary **manifold boundary**: the point has coordinate zero in a half-interval chart. It is not the frontier of an image in an ambient space. For example, the whole circle is its frontier in the plane, but the circle has no manifold boundary.

Compactness and boundary together distinguish the four connected models. With empty boundary the compact model is a circle and the noncompact model is a line. With nonempty boundary the compact model is a closed segment; it is the noncompact case that gives the ray. The ray can look bounded in a coordinate: $t\mapsto t/(1+t)$ identifies it smoothly with $[0,1)$. The missing value $1$ is not a second boundary point.

## Why a single boundary point suffices

Let $C$ be a connected noncompact component with nonempty boundary. Glue two copies of $C$ by identifying corresponding boundary points and no others. The resulting double has a smooth structure that can be seen directly in dimension one. Each boundary point has a half-interval neighbourhood containing no other boundary point. The boundary is closed, since the interior is open, and is at most countable, since it is discrete in a second-countable space. Enumerate it and shrink these charts in turn: take a shorter half-interval with compact closure inside its chart, avoiding the finitely many earlier closures. This is possible because those closures meet the boundary only at their own centres and are closed in the Hausdorff space $C$.

At each identified point use the chosen coordinate on one copy and its negative on the other. These signed charts map onto open intervals and do not overlap one another. Away from the seam use the original interior charts on each copy. On their overlaps with a signed chart the sign is constant, so the transitions in both directions are smooth. The two inclusions identify the original smooth structures with the structures on the two closed sides: at the seam their coordinate formulas are $u\mapsto u$ and $u\mapsto -u$ on a half-interval. Interchanging the copies is smooth there by the same formulas.

The double is Hausdorff: points over distinct points of $C$ can be separated by pulling back disjoint neighbourhoods along the fold map to $C$; distinct points over the same point lie in the two open interiors. Countable bases of the interiors and countable interval bases in the seam charts give a countable base for the double. The two connected copies meet, so their union is connected. Each copy is closed, since its complement is the other open interior. A compact double would therefore make $C$ compact. The connected boundaryless classification now identifies the double with a line, not a circle.

On this line the interchange is a nonidentity involution. It cannot be increasing: moving any point strictly up or down would move it farther in the same direction on the second application. It is therefore decreasing. Write the interchange as $s$ and choose a moved point $a$ with $s(a)>a$, exchanging the two points if necessary. The continuous function $x\mapsto x-s(x)$ is negative at $a$ and positive at $s(a)$, so it vanishes between them. Strict decrease of $s$ rules out a second fixed point. Its fixed set is exactly the seam. Removing that point leaves two open rays. Each ray, being connected, lies in just one of the two open interiors; the interchange exchanges the rays and the interiors. Thus each closed copy is a ray together with its endpoint. The line diffeomorphism restricts to a diffeomorphism on each closed side, including at the endpoint by the signed charts.

## Expansion

- Decompose a smooth one-manifold with boundary as the disjoint union of at most countably many open connected components: connected chart neighbourhoods make the components open, and each contains a distinct member of a countable base.
- Construct the smooth boundaryless double of a connected one-manifold with nonempty boundary using disjoint half-interval charts; identify the smooth side inclusions and the boundary as the fixed set of the interchange.
- Identify a noncompact connected component with nonempty boundary with a smooth closed ray by applying the boundaryless classification to its double and locating the unique fixed point on the line.
- Count endpoints component by component. A compact total space has finitely many components by its open cover by components, so its boundary has twice as many points as there are segment components. Without compactness this parity need not hold: a circle and a segment together have two boundary points, and adjoining one ray gives three.

## Depends on

- [Hausdorff separation](../../../../../Topology/general-topology/hausdorff-separation/hausdorff-space.md)
- [Compactness in terms of open covers](../../../../../Topology/topological-spaces/neighbourhood-filters-and-limits/compact-space.md)

## Proof depends on

- [Compact subsets of Hausdorff spaces are closed](../../../../../Topology/general-topology/hausdorff-separation/compact-in-hausdorff-closed.md)
- [Closed subsets of compact spaces are compact](../../../../../Topology/compactness/closed-subset-compact.md)
- [Intermediate value theorem](../../../../../Analysis/real-functions/continuity-and-functional-equations/intermediate-value-theorem.md)

- [Connected smooth one-manifolds without boundary](connected-boundaryless-one-manifold-clas.md)
- [Compact connected smooth one-manifolds with possibly empty boundary](compact-connected-one-manifold-with-boun.md)

## Sources

- Bruno Martelli, *Manifolds: An Introduction to Differential Topology and Geometry*, 12 June 2026, [Definition 6.1.1, p. 176](https://people.dm.unipi.it/martelli/didattica/matematica/2026/Manifolds.pdf#page=184) and [§6.1.15, Exercise 6.1.17, p. 182](https://people.dm.unipi.it/martelli/didattica/matematica/2026/Manifolds.pdf#page=190). The definition uses an abstract Hausdorff second-countable space with a smooth half-space atlas. The exercise states the four connected diffeomorphism types; only the half-open interval is noncompact with nonempty boundary. It does not give the doubling argument above.
- Frédéric Paulin, [*Introduction topologique à la géométrie*](https://www.imo.universite-paris-saclay.fr/~frederic.paulin/notescours/cours_GeometrieM1Orsay.pdf#page=190), Orsay M1, 2025–2026, §5.2, Theorem 5.7, pp. 190–192, and §5.3, Lemma 5.11, p. 193. The theorem treats embedded smooth curves; the proof above passes instead from an abstract component to its double. The compact endpoint count is used in Lemma 5.11.
- Frédéric Paulin, [*Géométrie différentielle élémentaire*](https://www.imo.universite-paris-saclay.fr/~frederic.paulin/notescours/coursENS_geodiff.pdf#page=119), ENS, 2006–2007, E.1, p. 8, and E.90 with its solution sketch, pp. 119, 140; [*Variétés différentielles et formes différentielles*](https://www.imo.universite-paris-saclay.fr/~frederic.paulin/notescours/polyPaulin2018.pdf#page=4), 2018–2019, E.1, p. 7 (PDF sheet 4, left). The E.1 exercises concern topological manifolds without boundary; E.90 gives the smooth boundaryless comparison, not the ray case.
