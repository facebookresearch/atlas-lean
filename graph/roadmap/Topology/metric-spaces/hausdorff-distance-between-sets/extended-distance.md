# Extended Hausdorff distance

Let $X$ be an extended pseudometric space, with distance $d$ taking values in $[0,\infty]$. For subsets $A,B\subseteq X$, put

$$e(A,B)=\sup_{a\in A}\inf_{b\in B}d(a,b).$$

The extended Hausdorff distance is $D(A,B)=\max\{e(A,B),e(B,A)\}$. Both extrema in the definition of $e$ are taken in $[0,\infty]$: the supremum over an empty set is $0$, and the infimum over an empty set is $\infty$.

## Sources

- The mathlib Community, *mathlib4*, [`Metric.hausdorffEDist`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Topology/MetricSpace/HausdorffDistance.lean#L257-L260), revision `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`.
- Jiří Lebl, [*Basic Analysis I*](https://www.jirka.org/ra/), v6.3, §7.1, Exercise 7.1.8, p. 262, for the formula on nonempty bounded subsets of a metric space and the note about allowing infinite distances for nonempty sets. The extended pseudometric domain and the empty-set conventions above are those of the linked definition.
