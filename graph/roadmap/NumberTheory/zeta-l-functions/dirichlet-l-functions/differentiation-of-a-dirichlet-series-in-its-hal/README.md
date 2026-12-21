# Differentiation of a Dirichlet series in its half-plane of absolute convergence

Let $f:\mathbb N\to\mathbb C$ and $D_f(s)=\sum_{n\ge1}f(n)n^{-s}$. Write $\sigma_a(f)$ for the infimum (in the extended reals) of the real $x$ such that $\sum_{n\ge1}|f(n)|n^{-x}$ converges. For every complex $s$ with $\Re(s)>\sigma_a(f)$, $D_f$ is complex differentiable at $s$ with derivative $-D_g(s)$, where $g(n)=f(n)\log n$ for $n\ge1$. The zeroth coefficient contributes to neither series.

## Idea

Each term varies with $s$ like an exponential whose rate is minus the logarithm of its index. The strict inequality on the real part leaves space to differentiate without crossing the boundary of absolute convergence.

## Statements

- [The derivative weights coefficients by logarithms](the-derivative-weights-coefficients-by-logarithm.md) — `LSeries_hasDerivAt`.

## In Mathlib

- [`LSeries`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/NumberTheory/LSeries/Basic.lean#L164 "LSeries") — The Dirichlet series omits the zeroth coefficient and is assigned zero where it does not converge absolutely.
- [`LSeries.abscissaOfAbsConv`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/NumberTheory/LSeries/Convergence.lean#L32 "LSeries.abscissaOfAbsConv") — The abscissa controlling absolute convergence.
- [`LSeries.iteratedDeriv_alternating`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/NumberTheory/LSeries/Positivity.lean#L41 "LSeries.iteratedDeriv_alternating") — Signs of successive derivatives with nonnegative coefficients.
- [`LSeries_add`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/NumberTheory/LSeries/Linearity.lean#L46 "LSeries_add") — Linearity of convergent Dirichlet series.
