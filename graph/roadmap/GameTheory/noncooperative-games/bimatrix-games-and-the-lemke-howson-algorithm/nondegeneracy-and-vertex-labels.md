# Nondegeneracy and vertex labels in a bimatrix game

Let $M,N$ be finite nonempty strategy sets and $A,B \in \mathbb R^{M \times N}$ the row and column payoff matrices. Suppose their entries are nonnegative, $A$ has no zero column and $B$ has no zero row. Write $P$ for the best-response polytope given by $x \ge 0$, $B^\top x \le \mathbf 1$ and $Q$ for the one given by $y \ge 0$, $Ay \le \mathbf 1$, with $\mathbf 1$ the vector of ones. Count tight inequalities by their indices in these systems.

The following conditions are equivalent:

1. The game is nondegenerate: for either player and every probability distribution over that player's strategies, the number of pure best responses of the other player is at most the number of strategies assigned positive probability.
2. Every vertex of $P$ has exactly $|M|$ tight inequalities and every vertex of $Q$ has exactly $|N|$. Here vertices are extreme points, and each tight inequality contributes its own label, even if another inequality defines the same face.

## Depends on

- [Nondegenerate bimatrix game](is-nondegenerate.md)
- [Best response polytopes of a bimatrix game](bimatrix-polyhedral-theory/best-response-polytopes-of-a-bimatrix-game.md)
- [Binding inequalities of a polyhedron](binding-inequalities-of-a-polyhedron.md)

## Proof depends on

- [Boundedness and dimension of the best-response polytopes](best-response-polytope-dimensions.md)
- [Membership in the tight label set](mem-tight-labels.md)
- [Minkowski–Weyl decomposition theorem for polyhedra](../../../Combinatorics/polytopes-simplicial-complexes/polyhedral-combinatorics-and-linear-programming/minkowski-weyl-polyhedron-decomposition.md), for the bounded case.

## Sources

- David Pritchard, [*The Lemke-Howson Algorithm*](https://ints.io/daveagp/co456/lemke-howson.pdf), CO 456 Game Theory, Notes 3, University of Waterloo, Fall 2008, Assumption 1 (p. 1), §1, Assumption 2 and the definition of degeneracy (p. 2), and §3, Proposition 2 (p. 7). The notes state the equivalence without proof.
