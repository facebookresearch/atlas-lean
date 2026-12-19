# The derivative weights coefficients by logarithms

Let $f:\mathbb N\to\mathbb C$ and $D_f(s)=\sum_{n\ge1}f(n)n^{-s}$. Write $\sigma_a(f)$ for the infimum (in the extended reals) of the real $x$ such that $\sum_{n\ge1}|f(n)|n^{-x}$ converges. For every complex $s$ with $\Re(s)>\sigma_a(f)$, $D_f$ is complex differentiable at $s$ with derivative $-D_g(s)$, where $g(n)=f(n)\log n$ for $n\ge1$. The zeroth coefficient contributes to neither series.

Source: Mathlib, [Deriv, line 81](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/NumberTheory/LSeries/Deriv.lean#L81 "LSeries_hasDerivAt").
