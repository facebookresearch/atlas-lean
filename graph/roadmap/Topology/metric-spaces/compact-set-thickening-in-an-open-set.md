# A thickening of a compact set stays inside an open set containing it

Let $X$ be a pseudo extended-metric space (distances may be infinite), $K\subseteq X$ compact and $U\subseteq X$ open with $K\subseteq U$. For $\delta>0$ let $K_\delta$ be the open $\delta$-thickening of $K$: the set of points of $X$ at distance less than $\delta$ from some point of $K$ (empty if $K$ is empty). Then there is $\delta>0$ with $K_\delta\subseteq U$.

## Sources

- Mathlib, `IsCompact.exists_thickening_subset_open` in `Mathlib.Topology.MetricSpace.Thickening`, at the pinned commit <https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Topology/MetricSpace/Thickening.lean#L438-L440>, where `thickening` is defined for a pseudo extended-metric space as the set of points at distance less than $\delta$ from some point of the set.
