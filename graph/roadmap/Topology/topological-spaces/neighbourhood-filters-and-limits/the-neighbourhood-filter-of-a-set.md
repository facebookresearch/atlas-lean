# The neighbourhood filter of a set

For a subset $s$ of a topological space, the neighbourhood filter of $s$ is the supremum of the neighbourhood filters of the points of $s$. Here filters are ordered so that $F\le G$ means that every member of $G$ belongs to $F$, and the principal filter of a set $U$ consists of all supersets of $U$. Equivalently, a set $A$ belongs to it exactly when some open set $U$ satisfies $s\subseteq U\subseteq A$. In particular the neighbourhood filter of the empty set contains every subset, so it is the least filter $\bot$ in this order, and the neighbourhood filter of a singleton $\{x\}$ is the neighbourhood filter of $x$.

## Sources

Source: Mathlib, [`nhdsSet`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Topology/Defs/Filter.lean#L164 "nhdsSet").
