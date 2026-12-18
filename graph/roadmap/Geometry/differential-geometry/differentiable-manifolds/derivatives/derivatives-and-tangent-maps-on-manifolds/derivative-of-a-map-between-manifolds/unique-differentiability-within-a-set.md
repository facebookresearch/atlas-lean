# Unique differentiability within a set

Let $\mathbb{K}$ be a nontrivially normed field, $E$ a normed space over $\mathbb{K}$, $I$ a model with corners on $E$ with model space $H$, and $M$ a topological space with an atlas of charts to $H$; no smoothness of the transition maps is assumed.

For a set $s\subseteq M$ and a point $x\in M$, let $\varphi$ be the extended chart of $M$ at $x$ (the preferred chart at $x$ followed by $I$) and $A=\{y\in\operatorname{range}I:\varphi^{-1}(y)\in s\}$. Then $s$ has unique differentiability at $x$ when $A$ has unique differentiability at $\varphi(x)$ in $E$:

1. the $\mathbb{K}$-linear span of the tangent cone of $A$ at $\varphi(x)$ is dense in $E$, and
2. $\varphi(x)$ lies in the closure of $A$.

## Sources

- Mathlib, [`UniqueMDiffWithinAt`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Geometry/Manifold/MFDeriv/Defs.lean#L202 "UniqueMDiffWithinAt").
