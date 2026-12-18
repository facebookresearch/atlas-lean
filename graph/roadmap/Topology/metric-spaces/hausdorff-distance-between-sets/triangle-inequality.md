# Triangle inequality with a finite first leg

Let $A,B,C$ be subsets of a pseudometric space. If the [Extended Hausdorff distance](extended-distance.md) $D(A,B)$ is finite, then the [Real-valued Hausdorff distance](real-distance.md) satisfies

$$H(A,C)\le H(A,B)+H(B,C).$$

There is no finiteness hypothesis on $D(B,C)$ or $D(A,C)$; their real-valued counterparts are zero when the corresponding extended distance is infinite.

## Sources

- The mathlib Community, *mathlib4*, [`Metric.hausdorffDist_triangle`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Topology/MetricSpace/HausdorffDistance.lean#L787-L793), revision `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`.
