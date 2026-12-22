# Pullback by the derivative within a set

Let $M$ and $N$ be topological spaces with charts and models with corners in normed vector spaces over a common nontrivially normed field $k$. Let $f:M\to N$ be a map, $V$ a vector field assigning $V(y)\in T_yN$ to each $y\in N$, and $S\subseteq M$. At $x\in M$ take the manifold derivative $D_S f(x):T_xM\to T_{f(x)}N$ within $S$. The pullback within $S$ has value $D_S f(x)^{-1}(V(f(x)))$ if this derivative has a continuous linear inverse, and value zero otherwise. No regularity of $V$ or membership $x\in S$ is assumed.

## Sources

- Mathlib, [`VectorField.mpullbackWithin`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Geometry/Manifold/VectorField/Pullback.lean#L99 "VectorField.mpullbackWithin").
