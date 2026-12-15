# Smoothness of the function determined by bump radii

Let $M$ be a topological space charted on $H$, with a model with corners $I:H\to E$ in a finite-dimensional real normed vector space. Fix $c\in M$ and its preferred extended chart $e$ (the preferred chart followed by $I$). A bump centred at $c$ specifies radii $0<r_{\rm in}<r_{\rm out}$ such that the closed outer ball around $e(c)$, intersected with $I(H)$, lies in the chart target. Write $b:M\to\mathbb R$ for the associated function: the model bump in these coordinates on the chart domain, and zero off that domain. If $M$ is Hausdorff and the charts make it a $C^\infty$ manifold for $I$, then $b$ is $C^\infty$ on $M$ with the ordinary real model on its target.

## Sources

- Mathlib, [`SmoothBumpFunction.contMDiff`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Geometry/Manifold/BumpFunction.lean#L295 "SmoothBumpFunction.contMDiff").
- Mathlib, [`SmoothBumpFunction`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Geometry/Manifold/BumpFunction.lean#L69 "SmoothBumpFunction").
- Mathlib, [`SmoothBumpFunction.toFun`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Geometry/Manifold/BumpFunction.lean#L82 "SmoothBumpFunction.toFun").
