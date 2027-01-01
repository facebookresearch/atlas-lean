# Boundedness and dimension of the best-response polytopes

Let $M$ and $N$ be finite nonempty sets of row and column strategies. Let $A,B \in \mathbb R^{M \times N}$ be the row and column payoff matrices. Assume all entries are nonnegative, every column of $A$ contains a positive entry and every row of $B$ contains a positive entry.

Then the best-response regions

$$
P = \{x \in \mathbb R^M : x \ge 0,\ B^\top x \le \mathbf 1\},
\qquad
Q = \{y \in \mathbb R^N : y \ge 0,\ Ay \le \mathbf 1\}
$$

are bounded and full-dimensional: their affine dimensions are $|M|$ and $|N|$, respectively. The inequalities are coordinatewise and $\mathbf 1$ denotes the vector of ones in the corresponding space.

## Depends on

- [Best response polytopes of a bimatrix game](bimatrix-polyhedral-theory/best-response-polytopes-of-a-bimatrix-game.md)
- [Dimension of a polytope](../../../Combinatorics/polytopes-simplicial-complexes/faces-of-convex-polytopes/dim.md)

## Proof depends on

- [Best-response inequalities in coordinates](mem-best-response-polytope-iff.md)

## Sources

- David Pritchard, [*The Lemke-Howson Algorithm*](https://ints.io/daveagp/co456/lemke-howson.pdf), CO 456 Game Theory, Notes 3, University of Waterloo, Fall 2008, Assumption 1 (p. 1) and §1, p. 2 (definitions of both polytopes and the dimension and boundedness assertions before Assumption 2).
