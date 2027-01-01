# Extended distance is bounded by the length of any connecting walk

Let $u$ and $v$ be vertices of a simple graph $G$. For any walk from $u$ to $v$ with $n$ edges, the extended distance from $u$ to $v$ is at most $n$. Extended distance takes values in $\mathbb N\cup\{\infty\}$, with $\infty$ for pairs that no walk joins.

## Sources

- Mathlib, revision `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`: [SimpleGraph.edist_le](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Combinatorics/SimpleGraph/Metric.lean#L69 "SimpleGraph.edist_le").
