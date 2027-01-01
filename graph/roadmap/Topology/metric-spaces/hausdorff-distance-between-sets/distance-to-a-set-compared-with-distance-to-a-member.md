# Distance to a set compared with distance to a member

Let $(X,d)$ be a pseudometric space, let $S\subseteq X$ and let $x,y\in X$. If $y\in S$, then

$$
d(x,S)\le d(x,y),\qquad d(x,S)=\inf_{z\in S}d(x,z).
$$

The point-to-set distance is taken to be zero for the empty set, which the hypothesis $y\in S$ excludes.

## Sources

- Mathlib, [`Metric.infDist_le_dist_of_mem`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Topology/MetricSpace/HausdorffDistance.lean#L502-L504), [pseudometric hypothesis](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Topology/MetricSpace/HausdorffDistance.lean#L459) and [point-to-set distance](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Topology/MetricSpace/HausdorffDistance.lean#L463-L481).
