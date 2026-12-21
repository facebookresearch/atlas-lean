# Point derivation

Let $M$ be a charted space modelled on $H$, with a model with corners $I$ embedding $H$ into a normed space $E$ over a nontrivially normed field $𝕜$, and let $x\in M$. A point derivation at $x$ is a $𝕜$-linear map $v$ from the algebra of $C^\infty$ functions $M\to𝕜$ to $𝕜$ such that $v(1)=0$ and $v(fg)=f(x)\,v(g)+g(x)\,v(f)$.

## Idea

A tangent vector at $x$ acts on functions by differentiation in its direction. This action is linear and obeys the product rule at $x$. Point derivations take these two properties as the definition, giving a purely algebraic notion of tangent vector. On $\mathbb R$, the map $f\mapsto f'(0)$ is a point derivation at $0$. For finite-dimensional real $C^\infty$ manifolds, point derivations correspond exactly to tangent vectors, but this fails in general.

A smooth map $f:M\to M'$ pushes point derivations forward: $v$ at $x$ goes to $g\mapsto v(g\circ f)$ at $f(x)$. The chain rule is built into this definition.

## Statements

- [Point derivation at a point](point-derivation-at-a-point.md) — the definition.
- [Pushing a point derivation to a specified image point](pushing-a-point-derivation-to-a-specified-image.md)
- [The chain rule for point derivations](the-chain-rule-for-point-derivations.md)

## Sources

- Mathlib, [`PointDerivation`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Geometry/Manifold/DerivationBundle.lean#L89 "PointDerivation").
