# The tangent space of the sphere is an orthogonal complement

Let $E$ be a real inner product space of dimension $n+1$ over $\mathbb{R}$, let $S$ be its unit sphere with the stereographic charts modelled on $\mathbb{R}^n$ (with the identity model with corners), and let $v\in S$. Consider the derivative at $v$ of the inclusion $S\to E$, a map from the manifold $S$ to the normed space $E$, taken with values in $E$ itself: it is a continuous linear map from the tangent space $T_vS$ to $E$. Its range is the orthogonal complement of the line $\mathbb{R}v$, that is, $v^\perp=\{w\in E:\langle v,w\rangle=0\}$.

## Sources

- Mathlib, [`range_mvfderiv_subtypeVal`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Geometry/Manifold/Instances/Sphere.lean#L487 "range_mvfderiv_subtypeVal").
