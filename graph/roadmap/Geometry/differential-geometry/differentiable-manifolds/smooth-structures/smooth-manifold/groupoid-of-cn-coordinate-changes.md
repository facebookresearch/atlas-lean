# Groupoid of C^n coordinate changes

Let $\mathbb{k}$ be a nontrivially normed field, $E$ a normed vector space over $\mathbb{k}$, $H$ a topological space and $I$ a model with corners on $E$ with model space $H$. Let $n\in\mathbb{N}\cup\{\infty,\omega\}$ a smoothness exponent ($\omega$ meaning analytic).

The $C^n$ groupoid of $H$ for $I$ is the structure groupoid on $H$ whose members are the open partial homeomorphisms $f$ of $H$, from an open set $S\subseteq H$ onto an open set $T\subseteq H$, such that $I\circ f\circ I^{-1}$ is $C^n$ on the set of $y\in I(H)$ with $I^{-1}(y)\in S$, and $I\circ f^{-1}\circ I^{-1}$ is $C^n$ on the set of $y\in I(H)$ with $I^{-1}(y)\in T$, $C^n$ on a set meaning $C^n$ over $\mathbb{k}$ in the sense of derivatives within that set.

## Sources

- Mathlib, [`contDiffGroupoid`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Geometry/Manifold/IsManifold/Basic.lean#L673 "contDiffGroupoid").
