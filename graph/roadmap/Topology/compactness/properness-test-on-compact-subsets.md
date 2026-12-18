# Testing properness by compact inverse images

Let $X$ be a topological space and $Y$ a Hausdorff space whose topology is determined by its compact subsets: a set is open precisely when its intersection with each compact subset is relatively open there. A map $p:X\to Y$ is proper if and only if it is continuous and $p^{-1}(K)$ is compact for every compact $K\subseteq Y$.

Here a proper map is continuous and lifts cluster points: for every filter $\mathcal F$ on $X$, each cluster point of its image filter is the image of a cluster point of $\mathcal F$.

## Sources

- Mathlib, [`isProperMap_iff_isCompact_preimage`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Topology/Maps/Proper/CompactlyGenerated.lean#L25-L36), [`IsProperMap`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Topology/Maps/Proper/Basic.lean#L73-L81) and [`CompactlyCoherentSpace.isOpen_iff`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Topology/Compactness/CompactlyCoherentSpace.lean#L64-L68).
