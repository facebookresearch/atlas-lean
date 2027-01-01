# Properness and compact inverse images

Let $X$ be a topological space, $Y$ a Hausdorff [compactly coherent space](../../../../Topology/compactness/compactly-coherent-spaces/testing-openness-on-compact-subspaces.md), and $f:X\to Y$ a function. The following conditions are equivalent:

1. $f$ is continuous and lifts cluster points: for every [filter](../../../../Order/filters/filter-bases/filters-on-a-type/filters-on-a-type.md) $\mathcal F$ on $X$ and every cluster point $y$ of its image filter, there is a cluster point $x$ of $\mathcal F$ with $f(x)=y$.
2. $f$ is continuous and has [compact inverse images](../../../../Analysis/complex-analysis/proper-holomorphic-maps-from-products/proper-map-by-compact-preimages.md): for every compact $K\subseteq Y$, the set $f^{-1}(K)$ is compact in $X$.

The first condition is the filter definition of properness. The image filter consists of the sets $V\subseteq Y$ with $f^{-1}(V)\in\mathcal F$. A point is a cluster point of a filter if every neighborhood of the point meets every member of the filter.

## Sources

- Mathlib, [`isProperMap_iff_isCompact_preimage`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Topology/Maps/Proper/CompactlyGenerated.lean#L29 "isProperMap_iff_isCompact_preimage").
