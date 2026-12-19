# The extended diameter of a simple graph

Let $G$ be a simple graph on a vertex set $V$. The **extended distance** between vertices $u$ and $v$ is the least length of a walk from $u$ to $v$ in $G$, and $\infty$ if there is no such walk. The **extended diameter** of $G$ is the supremum, in $\mathbb N\cup\{\infty\}$, of the extended distances between all pairs of vertices. It is $\infty$ when $G$ is not connected or when its distances are not bounded.

## Sources

- Mathlib, revision `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`: [SimpleGraph.ediam](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Combinatorics/SimpleGraph/Diam.lean#L128 "SimpleGraph.ediam"), [SimpleGraph.ediam_def](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Combinatorics/SimpleGraph/Diam.lean#L134 "SimpleGraph.ediam_def"), with the extended distance [SimpleGraph.edist](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Combinatorics/SimpleGraph/Metric.lean#L54 "SimpleGraph.edist").
