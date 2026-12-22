# Pushing a point derivation to a specified image point

Let $M$ and $N$ be topological spaces with charts and models with corners in normed vector spaces over a common nontrivially normed field $k$. For $x\in M$, a point derivation is a $k$-linear functional on smooth $k$-valued functions with the product rule at $x$: $v(ab)=a(x)v(b)+b(x)v(a)$. Given a bundled smooth map $f:M\to N$, $y\in N$ and an equality $f(x)=y$, its differential with this specified target point is the $k$-linear map from point derivations at $x$ to point derivations at $y$ sending $v$ to $h\mapsto v(h\circ f)$. Here $h$ ranges over the smooth $k$-valued functions on $N$.

## Sources

- Mathlib, [`hfdifferential`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Geometry/Manifold/DerivationBundle.lean#L126 "hfdifferential").
