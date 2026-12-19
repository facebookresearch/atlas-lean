# Local presentations in pairs of charts

Let $M$ and $N$ be topological spaces with atlases of charts, each with a specified model with corners from its chart space into a normed vector space over a nontrivially normed field $k$. Let $n$ be a nonnegative integer, $\infty$ (smooth regularity) or $\omega$ (analytic regularity). For $f:M\to N$, let $P(f,e,d)$ be any predicate involving the map and a source and a target chart. A local presentation at $x\in M$ consists of charts $e,d$ in the respective maximal $C^n$ atlases such that $x\in\operatorname{dom}(e)$, $f(x)\in\operatorname{dom}(d)$, $f(\operatorname{dom}(e))\subseteq\operatorname{dom}(d)$ and $P(f,e,d)$ holds. Here the maximal atlases test chart transitions in both directions against the original charts, using the specified models. The lifted property at $x$ is the proposition that such a presentation exists.

## Idea

The condition asks for a pair of charts that works. It also requires the whole source chart domain to map into the target chart domain.

## Statements

- [A pair of charts witnessing a local map property](a-pair-of-charts-witnessing-a-local-map-property.md)
- [Points admitting a local presentation form an open set](points-admitting-a-local-presentation-form-an-op.md)

## Background

- [Compatibility in a maximal atlas](../compatibility-in-a-maximal-atlas/README.md)

## Sources

- Mathlib, [`Manifold.LiftSourceTargetPropertyAt`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Geometry/Manifold/LocalSourceTargetProperty.lean#L100 "Manifold.LiftSourceTargetPropertyAt").
