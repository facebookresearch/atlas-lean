# Open sets are supports of smooth functions

Let $E$ be a finite-dimensional real normed space, $I$ a model with corners on $E$, and $M$ a $C^\infty$ manifold modelled on $I$ that is Hausdorff and $\sigma$-compact. Let $n$ be a natural number or $\infty$. For every open set $s\subseteq M$ there is a $C^n$ function $f:M\to\mathbb{R}$ (with respect to $I$ and the trivial model on $\mathbb{R}$) with $f(x)\ge0$ for all $x\in M$ and support exactly $s$, that is, $\{x\in M:f(x)\ne0\}=s$.

## Sources

- Mathlib, [`IsOpen.exists_contMDiff_support_eq`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Geometry/Manifold/PartitionOfUnity.lean#L706 "IsOpen.exists_contMDiff_support_eq").
