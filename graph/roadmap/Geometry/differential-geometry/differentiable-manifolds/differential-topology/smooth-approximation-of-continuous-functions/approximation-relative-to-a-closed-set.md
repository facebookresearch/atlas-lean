# Approximation fixed on a closed set

Let $M$ be a Hausdorff, $\sigma$-compact $C^\infty$ manifold with a model with corners in a finite-dimensional real normed vector space. Let $F$ be a real normed vector space with its standard model. Fix $n\in\mathbb N\cup\{\infty\}$ and continuous maps $f:M\to F$ and $\varepsilon:M\to(0,\infty)$. Suppose $S$ is closed in $M$, $U$ contains an open neighbourhood of $S$, and $f$ is $C^n$ on $U$ (with derivatives taken within $U$).

There is a $C^n$ map $g:M\to F$ such that $\|g(x)-f(x)\|<\varepsilon(x)$ for every $x\in M$, $g=f$ on $S$, and $g(x)=0$ at every zero of $f$.

Source: Mathlib, [`Continuous.exists_contMDiff_approx_and_eqOn`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Geometry/Manifold/SmoothApprox.lean#L78 "Continuous.exists_contMDiff_approx_and_eqOn").
