# Pivoting at a vertex of a simple polytope

Let $C \subseteq \mathbb R^d$ be a nonempty bounded polyhedron of affine dimension $d$, given by inequalities indexed by a finite set $K$. Write $\beta(v) \subseteq K$ for the indices of the inequalities tight at a vertex $v$. Assume simplicity in this presentation: $|\beta(v)| = d$ at every vertex.

Then the graph of $C$, with each vertex $v$ labelled by $\beta(v)$, is a [labelled graph of dimension $d$](the-labelled-vertex-interface-of-the-lemke-howso/labeled-graph.md). More explicitly, distinct vertices have distinct label sets. Each vertex $v$ has exactly $d$ neighbours along edges of $C$, and for each $k \in \beta(v)$ there is exactly one such neighbour $w$ with

$$
\beta(w) \cap \beta(v) = \beta(v) \setminus \{k\}.
$$

For $d=0$ the degree is zero and there is no label to drop.

## Depends on

- [Polytope](../../../Combinatorics/polytopes-simplicial-complexes/polyhedral-combinatorics-and-linear-programming/polyhedra-and-cones-basic-definitions/is-polytope.md)
- [Dimension of a polytope](../../../Combinatorics/polytopes-simplicial-complexes/faces-of-convex-polytopes/dim.md)
- [The graph of a polytope](../../../Combinatorics/polytopes-simplicial-complexes/faces-of-convex-polytopes/graph.md)
- [Binding inequalities of a polyhedron](binding-inequalities-of-a-polyhedron.md)
- [Labelled graph of dimension $d$](the-labelled-vertex-interface-of-the-lemke-howso/labeled-graph.md)

## Proof depends on

- [Minkowski–Weyl decomposition theorem for polyhedra](../../../Combinatorics/polytopes-simplicial-complexes/polyhedral-combinatorics-and-linear-programming/minkowski-weyl-polyhedron-decomposition.md), for the finite convex hull presentation of a bounded polyhedron.

## Sources

- David Pritchard, [*The Lemke-Howson Algorithm*](https://ints.io/daveagp/co456/lemke-howson.pdf), CO 456 Game Theory, Notes 3, University of Waterloo, Fall 2008, §1, pp. 2–3 (simplicity, binding subsystem and Theorem 2(a)–(c)).
- Michel X. Goemans, [*Linear Programming and Polyhedral Combinatorics*](https://math.mit.edu/~goemans/18433S09/polyhedral.pdf), MIT 18.433, Handout 6, February 20, 2009, §3.3, Theorems 3.5 and 3.9 and the definition of adjacency in Exercise 3-9 (pp. 6–7, 9–10).
