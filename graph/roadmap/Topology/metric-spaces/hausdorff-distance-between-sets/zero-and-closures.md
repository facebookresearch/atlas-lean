# Zero Hausdorff distance and equality of closures

Let $A$ and $B$ be subsets of a pseudometric space whose [Extended Hausdorff distance](extended-distance.md) is finite. Their [Real-valued Hausdorff distance](real-distance.md) vanishes if and only if they have the same closure in the ambient space:

$$H(A,B)=0\quad\Longleftrightarrow\quad\overline A=\overline B.$$

## Sources

- The mathlib Community, *mathlib4*, [`Metric.hausdorffDist_zero_iff_closure_eq_closure`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Topology/MetricSpace/HausdorffDistance.lean#L821-L825), revision `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`.
