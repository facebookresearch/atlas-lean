# Smooth bump function

Let $M$ be a space with an atlas modelled, through a model with corners $I$, on a real normed space $E$, and fix $c\in M$ with extended chart $\varphi$ at $c$. A smooth bump function centred at $c$ is given by two radii $0\lt r_{\mathrm{in}}\lt r_{\mathrm{out}}$ such that the closed ball of radius $r_{\mathrm{out}}$ about $\varphi(c)$, intersected with the range of $I$, lies inside the image of the chart. No finite-dimensionality or smoothness assumption enters the definition.

## Idea

A bump function is a smooth function that equals $1$ near a point and vanishes away from it. On $\mathbb{R}^n$ the standard construction uses $t\mapsto e^{-1/t}$ for $t>0$ (and $0$ for $t\le0$) to build a smooth function of the distance to the centre that is $1$ on a closed ball of radius $r_{\mathrm{in}}$ and $0$ outside the open ball of radius $r_{\mathrm{out}}$.

On a manifold one does this in the chart at $c$ and extends by $0$ outside the chart's domain. That extension is only reasonable if the outer ball sits well inside the chart, which is exactly the condition in the definition. Recording just the two radii keeps the notion simple: when $E$ is finite-dimensional, a standard smooth bump on $E$ with these radii, read through the chart, gives the function, and on a smooth Hausdorff manifold it is smooth. Bump functions are the building blocks of smooth partitions of unity, and they show that smooth functions can separate a point from a closed set.

## Statements

- [Smooth bump function centred at a point](smooth-bump-function-centred-at-a-point.md) — the definition.
- [A bump equals one near its centre](a-bump-equals-one-near-its-centre.md)
- [Smoothness of the function determined by bump radii](smoothness-of-the-function-determined-by-bump-ra.md)

## Sources

- Mathlib, [Mathlib/Geometry/Manifold/BumpFunction.lean](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Geometry/Manifold/BumpFunction.lean#L69 "SmoothBumpFunction"), for the definition and its properties.
