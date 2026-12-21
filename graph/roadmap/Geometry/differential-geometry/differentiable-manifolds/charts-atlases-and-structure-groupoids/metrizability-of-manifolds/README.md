# Metrizability of manifolds

Let $E$ be a finite-dimensional real normed space, $H$ a topological space with a model with corners $I$ embedding $H$ into $E$, and $M$ a charted space modelled on $H$. If $M$ is σ-compact and Hausdorff, then $M$ is metrizable. No smoothness of the charts is assumed: this is a statement about topological manifolds, possibly with boundary or corners.

## Idea

Near each point, $M$ looks like a piece of a finite-dimensional space, so $M$ is locally compact and each chart domain is second countable. Being σ-compact, $M$ is covered by countably many chart domains, hence second countable; and a locally compact Hausdorff space is regular. Urysohn's metrization theorem then says that a second-countable regular Hausdorff space is metrizable.

Both hypotheses matter. The line with two origins is σ-compact and locally Euclidean but not Hausdorff, hence not metrizable. The long line is Hausdorff and locally Euclidean but not σ-compact, and it is not metrizable either. Hausdorff and σ-compact are the usual standing assumptions on manifolds for this reason: they make distances available.

## Statements

- [Sigma-compact Hausdorff manifolds are metrizable](sigma-compact-hausdorff-manifold-metrizable.md)

## Sources

- Mathlib, [`Manifold.metrizableSpace`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Geometry/Manifold/Metrizable.lean#L28 "Manifold.metrizableSpace").
