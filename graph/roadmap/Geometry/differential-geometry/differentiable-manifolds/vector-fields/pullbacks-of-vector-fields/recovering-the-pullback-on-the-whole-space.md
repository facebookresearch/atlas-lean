# Recovering the pullback on the whole space

Let $M$ and $N$ be topological spaces with charts and models with corners in normed vector spaces over a common nontrivially normed field $k$. For any map $f:M\to N$ and any vector field $V$ on $N$, the pullback of $V$ along $f$ within $S=M$ equals the unrestricted pullback, as vector fields on $M$. Each takes $V(f(x))$ back by the continuous linear inverse of the respective derivative at $x$, with value zero if it has no such inverse.

See also: [Pullback of a vector field](../lie-bracket-of-vector-fields/pullback-of-a-vector-field.md).

## Sources

- Mathlib, [`VectorField.mpullbackWithin_univ`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Geometry/Manifold/VectorField/Pullback.lean#L198 "VectorField.mpullbackWithin_univ").
