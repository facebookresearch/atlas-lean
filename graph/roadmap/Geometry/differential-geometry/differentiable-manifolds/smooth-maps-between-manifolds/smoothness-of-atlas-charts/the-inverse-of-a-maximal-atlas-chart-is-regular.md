# The inverse of a maximal-atlas chart is regular on its target

Let $M$ be a topological space charted on a topological space $H$. Fix a model with corners $I:H\to E$ into a normed vector space over a nontrivially normed field $k$. Let $n$ be a nonnegative integer, $\infty$ (smooth regularity) or $\omega$ (analytic regularity). The maximal $C^n$ atlas consists of open partial homeomorphisms compatible with every original chart: both transition functions must be $C^n$ on their transition domains when read through $I$ in its range.

If $e:U\to V$ belongs to this maximal atlas, its inverse, as a map from $H$ to $M$, is $C^n$ on $V$ for the model $I$ on both sides.

## Sources

- Mathlib, [`contMDiffOn_symm_of_mem_maximalAtlas`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Geometry/Manifold/ContMDiff/Atlas.lean#L71 "contMDiffOn_symm_of_mem_maximalAtlas").
