# Cⁿ Riemannian metric on a vector bundle

Let $B$ be a charted space with a model with corners $I_B$ on a real normed space $E_B$, and let $n\in\mathbb{N}\cup\{\infty,\omega\}$. Let $E\to B$ be a real topological vector bundle whose model fibre $F$ is a real normed space, and whose fibres are topological additive groups with continuous scalar multiplication by constants. A $C^n$ Riemannian metric on $E$ assigns to each $b\in B$ a continuous bilinear form $g_b:E_b\times E_b\to\mathbb{R}$ with these properties:

- $g_b(v,w)=g_b(w,v)$ for all $v,w\in E_b$;
- $g_b(v,v)>0$ for every $v\neq0$ in $E_b$;
- the set $\{v\in E_b:g_b(v,v)<1\}$ is bounded, in the von Neumann sense, in the topological vector space $E_b$;
- $b\mapsto g_b$ is a $C^n$ section, with respect to $I_B$, of the bundle of continuous bilinear forms on the fibres, whose model fibre is the space of continuous bilinear forms on $F$.

## Sources

- Mathlib, [`Bundle.ContMDiffRiemannianMetric`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Geometry/Manifold/VectorBundle/Riemannian.lean#L245 "Bundle.ContMDiffRiemannianMetric").
