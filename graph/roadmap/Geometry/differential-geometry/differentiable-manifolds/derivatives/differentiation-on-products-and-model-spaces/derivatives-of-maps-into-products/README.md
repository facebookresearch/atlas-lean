# Derivatives of maps into products

Let $M$, $N$ and $P$ be charted topological spaces, each with a model with corners from its chart space into a normed space over the same nontrivially normed field $K$. Suppose $f:M\to N$ and $g:M\to P$ are manifold differentiable at $x\in M$. Give $N\times P$ the product model and set $h(y)=(f(y),g(y))$. Its derivative sends each $v\in T_xM$ to $(df_x(v),dg_x(v))$ in $T_{f(x)}N\times T_{g(x)}P$.

## Idea

Each component map sees the same input tangent vector. Its two images are the two coordinates of a single vector in the tangent space of the product.

## Statements

- [The derivative of a pair of maps](derivative-of-a-pair.md)
- [The derivative of the first projection](derivative-of-the-first-projection.md)
- [The derivative of the second projection](derivative-of-the-second-projection.md)

## In Mathlib

- [Pairing specified derivatives within a set](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Geometry/Manifold/MFDeriv/SpecificFunctions.lean#L215 "HasMFDerivWithinAt.prodMk")
