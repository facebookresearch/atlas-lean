# The manifold derivative of a pair is the pair of derivatives

Let $M,N,P$ be charted topological spaces with models with corners in normed vector spaces over the same nontrivially normed field $k$. Let $f:M\to N$ and $g:M\to P$ be manifold differentiable at $x\in M$ for these models. Give $N\times P$ the product model and set $h(y)=(f(y),g(y))$. Writing $T_xM$ for the tangent space and $df_x,dg_x,dh_x$ for the manifold derivatives, the continuous linear map $dh_x$ sends $v\in T_xM$ to $(df_x(v),dg_x(v))\in T_{f(x)}N\times T_{g(x)}P$. The maps need only be differentiable at the chosen point.

## Idea

On the real line, the two outputs of $h(t)=(t,t^2)$ record different changes. At $t=x$, a tangent increment $v$ produces $(v,2xv)$: both components use the same input vector, rather than independent increments from two source spaces.

Source: Mathlib, [`mfderiv_prodMk`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Geometry/Manifold/MFDeriv/SpecificFunctions.lean#L226 "mfderiv_prodMk").

## Statements

- [The differential of a map into a product on a tangent vector](statement.md)
- [Pairing specified derivatives along a subset](pairing-specified-derivatives-along-a-subset.md) — This gives the within-set version without assuming that a derivative along the set is unique.

## Background

- [Derivative of a map between manifolds](../derivatives-and-tangent-maps-on-manifolds/derivative-of-a-map-between-manifolds/README.md)
- [Extended charts](../../smooth-structures/extended-charts/README.md)
