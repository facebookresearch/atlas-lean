# Regularity of the map on tangent bundles

Let $M$ and $N$ be $C^1$ manifolds with models with corners in normed vector spaces over the same nontrivially normed field $k$. Let $m,n$ be differentiability orders (nonnegative integers, smooth order $\infty$, or analytic order $\omega$), with $m+1\leq n$. If $f:M\to N$ is $C^n$, then its tangent map $Tf:TM\to TN$, given by $(x,v)\mapsto(f(x),Df(x)v)$, is $C^m$ for the tangent-bundle models.

## Sources

- Mathlib, [`ContMDiff.contMDiff_tangentMap`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Geometry/Manifold/ContMDiffMFDeriv.lean#L338 "ContMDiff.contMDiff_tangentMap").
- Mathlib, [`tangentMap`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Geometry/Manifold/MFDeriv/Defs.lean#L352 "tangentMap").
