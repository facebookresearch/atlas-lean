# Ultrametric distance

Let $X$ be a set with a distance function $d \colon X \times X \to \mathbb{R}$. The distance is ultrametric if it
satisfies the strong triangle inequality $d(x, z) \le \max(d(x, y), d(y, z))$ for all $x, y, z \in X$. Nothing else is
required of $d$: the condition is stated for any real-valued distance function, not only for metrics.

## Sources

- The mathlib Community, *mathlib4* at revision fc4f59e577feb1a4956671bc04ac18aaaf8cd842, for the strong triangle inequality as a property of a distance function: `IsUltrametricDist`, https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Topology/MetricSpace/Ultra/Basic.lean#L45-L48.
