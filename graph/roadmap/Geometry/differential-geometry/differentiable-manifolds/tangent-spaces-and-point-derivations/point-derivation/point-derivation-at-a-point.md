# Point derivation at a point

Let $𝕜$ be a nontrivially normed field, $E$ a normed space over $𝕜$, $H$ a topological space, $I$ a model with corners embedding $H$ into $E$, and $M$ a topological space that is a charted space modelled on $H$. Let $C^\infty(M)$ be the $𝕜$-algebra of functions $M\to𝕜$ that are $C^\infty$ (infinitely differentiable, not necessarily analytic) for the model $I$ on $M$ and the model $𝕜$ on $𝕜$, with pointwise operations. Fix $x\in M$.

A point derivation at $x$ is a $𝕜$-linear map $v:C^\infty(M)\to𝕜$ such that $v(1)=0$ and, for all $f,g\in C^\infty(M)$,

$$
v(fg)=f(x)\,v(g)+g(x)\,v(f).
$$

## Sources

- Mathlib, [`PointDerivation`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Geometry/Manifold/DerivationBundle.lean#L89 "PointDerivation").
