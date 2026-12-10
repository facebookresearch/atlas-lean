# Singular manifold

Let $X$ be a topological space, let $k\in\mathbb{N}\cup\{\infty,\omega\}$, let $E$ be a finite-dimensional real normed vector space, and let $I$ be a model with corners on $E$ with model space $H$. A singular manifold on $X$, of class $C^k$ and modelled on $I$, consists of

1. a topological space $M$ with an atlas of charts with values in $H$, making it a $C^k$ manifold modelled on $I$;
2. the conditions that $M$ is compact and without boundary for $I$: every point of $M$ is an interior point, meaning that its image under the extended preferred chart at that point lies in the interior of the range of $I$;
3. a continuous map $f:M\to X$.

No Hausdorff or second-countability condition is imposed on $M$.

## Sources

- Mathlib, [`SingularManifold`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Geometry/Manifold/Bordism.lean#L111 "SingularManifold").
