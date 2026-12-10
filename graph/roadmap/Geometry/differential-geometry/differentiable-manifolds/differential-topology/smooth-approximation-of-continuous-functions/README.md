# Smooth approximation of continuous functions

Let $E$ be a finite-dimensional real normed vector space, let $F$ be a real normed vector space, let $I$ be a model with corners on $E$, and let $M$ be a smooth ($C^\infty$) manifold modelled on $I$ that is Hausdorff and $\sigma$-compact. Let $n\in\mathbb{N}\cup\{\infty\}$. Every continuous map $f:M\to F$ can be approximated by a $C^n$ map $g:M\to F$ to within any continuous positive error $\varepsilon(x)$ at every point, with $g$ vanishing wherever $f$ vanishes.

## Idea

The error allowance is a function, not a single constant: some regions can demand much closer agreement than others. The approximating map also stays zero wherever the original map is zero.

## Statements

- [Smooth approximation of continuous maps](smooth-approximation-of-continuous-maps.md) — the main statement.
- [Approximation fixed on a closed set](approximation-relative-to-a-closed-set.md) — the relative version also keeps the values on the prescribed set.

## Sources

- Mathlib, [`Continuous.exists_contMDiff_approx`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Geometry/Manifold/SmoothApprox.lean#L103 "Continuous.exists_contMDiff_approx").
