# Regularity of the tangent map over a subset

Let $M$ and $N$ be $C^1$ manifolds with models with corners in normed vector spaces over the same nontrivially normed field $k$. Let $m,n$ be differentiability orders (nonnegative integers, smooth order $\infty$, or analytic order $\omega$), with $m+1\leq n$. Let $S\subseteq M$ and suppose $f:M\to N$ is $C^n$ on $S$. Assume $S$ is a set of unique differentiability: for every $x\in S$ with preferred extended chart $e_x$ and source model with corners $I$, put $A_x=\{z\in\operatorname{range}(I):e_x^{-1}(z)\in S\}$, using the inverse function of the extended chart. Then $e_x(x)$ must belong to the closure of $A_x$, and the $k$-linear span of the tangent cone of $A_x$ at $e_x(x)$ must be dense in the model vector space.

The map $(x,v)\mapsto (f(x),D_Sf(x)v)$, formed with the manifold derivative within $S$, is $C^m$ on $\pi^{-1}(S)\subseteq TM$, where $\pi(x,v)=x$.

## Sources

- Mathlib, [`ContMDiffOn.contMDiffOn_tangentMapWithin`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Geometry/Manifold/ContMDiffMFDeriv.lean#L325 "ContMDiffOn.contMDiffOn_tangentMapWithin").
- Mathlib, [`UniqueMDiffOn`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Geometry/Manifold/MFDeriv/Defs.lean#L207 "UniqueMDiffOn").
- Mathlib, [`UniqueMDiffWithinAt`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Geometry/Manifold/MFDeriv/Defs.lean#L202 "UniqueMDiffWithinAt").
- Mathlib, [`UniqueDiffWithinAt`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Analysis/Calculus/TangentCone/Defs.lean#L145 "UniqueDiffWithinAt").
- Mathlib, [`tangentMapWithin`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Geometry/Manifold/MFDeriv/Defs.lean#L346 "tangentMapWithin").
