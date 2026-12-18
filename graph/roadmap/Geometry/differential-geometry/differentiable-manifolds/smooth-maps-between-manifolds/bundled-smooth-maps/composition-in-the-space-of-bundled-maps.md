# Composition in the space of bundled maps

Let $M,N$ and $Q$ be topological spaces with atlases of charts, each with a specified model with corners from its chart space into a normed vector space over a nontrivially normed field $k$. Let $n$ be a nonnegative integer, $\infty$ (smooth regularity) or $\omega$ (analytic regularity). Given a bundled $C^n$ map $g:M\to N$ and a bundled $C^n$ map $f:N\to Q$, their bundled composite is the map from $M$ to $Q$ with value $f(g(x))$ at $x$, together with its proof of $C^n$ regularity.

## Sources

- Mathlib, [`ContMDiffMap.comp`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Geometry/Manifold/ContMDiffMap.lean#L85 "ContMDiffMap.comp").
