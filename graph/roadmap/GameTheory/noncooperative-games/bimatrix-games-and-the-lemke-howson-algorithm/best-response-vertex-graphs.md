# The best-response polytopes give a pair of labelled graphs

Let a bimatrix game have finite nonempty row and column strategy sets $M,N$ of sizes $m,n$ and real payoff matrices $A,B$, respectively. Assume $A,B$ are entrywise nonnegative, with no zero column in $A$ and no zero row in $B$.

Use the common label set $K=M\sqcup N$ for the two best-response polytopes:

- On $P=\{x\in\mathbb R^M:x\ge 0,\ B^\top x\le\mathbf 1\}$ give $x$ the row labels $i$ with $x_i=0$ and the column labels $j$ with $(B^\top x)_j=1$.
- On $Q=\{y\in\mathbb R^N:y\ge 0,\ Ay\le\mathbf 1\}$ give $y$ the row labels $i$ with $(Ay)_i=1$ and the column labels $j$ with $y_j=0$.

Here $\mathbf 1$ is the vector of ones. Assume simplicity for these indexed inequalities: each vertex of $P$ has $m$ labels and each vertex of $Q$ has $n$. See [the vertex criterion for nondegeneracy](nondegeneracy-and-vertex-labels.md) for the equivalent condition on pure best responses.

Then the two vertex sets are finite, and their graphs, joining distinct extreme points precisely when their segment is an edge, form a [pair of labelled graphs](the-labelled-vertex-interface-of-the-lemke-howso/labeled-graph-pair.md) of dimensions $m,n$ with artificial pair $(0,0)$. In particular, on each side the labels distinguish vertices, the degree equals the dimension, and for each label of a vertex there is a unique neighbour retaining all its other labels but not that one. The two origins are vertices whose labels together cover $K$.

## Depends on

- [Best response polytopes of a bimatrix game](bimatrix-polyhedral-theory/best-response-polytopes-of-a-bimatrix-game.md)
- [Binding inequalities of a polyhedron](binding-inequalities-of-a-polyhedron.md)
- [The graph of a polytope](../../../Combinatorics/polytopes-simplicial-complexes/faces-of-convex-polytopes/graph.md)
- [Pair of labelled graphs for the Lemke–Howson algorithm](the-labelled-vertex-interface-of-the-lemke-howso/labeled-graph-pair.md)

## Proof depends on

- [Boundedness and dimension of the best-response polytopes](best-response-polytope-dimensions.md)
- [Pivoting at a vertex of a simple polytope](pivoting-at-a-simple-polytope-vertex.md)
- [Membership in the tight label set](mem-tight-labels.md)
- [Minkowski–Weyl decomposition theorem for polyhedra](../../../Combinatorics/polytopes-simplicial-complexes/polyhedral-combinatorics-and-linear-programming/minkowski-weyl-polyhedron-decomposition.md), for the bounded case.
- [The vertex set of a polytope is finite](../../../Combinatorics/polytopes-simplicial-complexes/faces-of-convex-polytopes/extreme-points-finite.md)

## Related topics

- [The labelled-vertex interface of the Lemke–Howson algorithm](the-labelled-vertex-interface-of-the-lemke-howso/README.md)
- [A nondegenerate bimatrix game has an odd number of Nash equilibria](odd-ncard-is-bimatrix-nash.md)

## Sources

- David Pritchard, [*The Lemke-Howson Algorithm*](https://ints.io/daveagp/co456/lemke-howson.pdf), CO 456 Game Theory, Notes 3, University of Waterloo, Fall 2008, Assumption 1 (p. 1), §1, label definitions and Assumption 2 (p. 2), Theorem 2(a)–(c) and its application to both polytopes (p. 3), Algorithm 3–0.1 and the proof of Claim 1 (pp. 3–4, initial vertices and their labels), and §3, Proposition 2 (p. 7).
- Michel X. Goemans, [*Linear Programming and Polyhedral Combinatorics*](https://math.mit.edu/~goemans/18433S09/polyhedral.pdf), MIT 18.433, Handout 6, February 20, 2009, §3.3, Definition 3.11 and Theorem 3.5 (pp. 6–7, finiteness of faces including vertices), Theorem 3.9 (p. 9) and Exercise 3-9 (p. 10, adjacency).
