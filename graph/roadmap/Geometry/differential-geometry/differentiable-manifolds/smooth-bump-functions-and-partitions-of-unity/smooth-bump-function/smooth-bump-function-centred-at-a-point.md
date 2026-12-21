# Smooth bump function centred at a point

Let $E$ be a real normed space, $I$ a model with corners on $E$ with model space $H$, and $M$ a topological space with an atlas of charts to $H$. No finite-dimensionality and no smoothness of the transition maps is assumed. Fix $c\in M$ and let $\varphi$ be the extended chart of $M$ at $c$ (the preferred chart at $c$ followed by $I$, with values in $E$).

A smooth bump function centred at $c$ consists of two real numbers $r_{\mathrm{in}}$ and $r_{\mathrm{out}}$ such that

1. $0\lt r_{\mathrm{in}}\lt r_{\mathrm{out}}$, and
2. the closed ball of radius $r_{\mathrm{out}}$ about $\varphi(c)$ in $E$, intersected with the range of $I$, is contained in the image $\varphi(U)$ of the domain $U$ of the chart.

The notion consists of this data only; it does not include a function.

## Sources

- Mathlib, [`SmoothBumpFunction`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Geometry/Manifold/BumpFunction.lean#L69 "SmoothBumpFunction").
