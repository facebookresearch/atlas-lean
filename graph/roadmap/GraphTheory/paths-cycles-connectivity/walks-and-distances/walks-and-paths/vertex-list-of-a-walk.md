# The vertex list of a walk in a simple graph

Let $G$ be a simple graph on a set $V$ and let $p$ be a walk from $u$ to $v$ in $G$, where $u,v\in V$. The **vertex list** of $p$ records all visits in traversal order, including the first and last, with repetitions retained.

The walk with no edge at $u$ has list $[u]$. For a walk formed by prepending a step from $u$ to $w$ to a walk $q$ from $w$ to $v$, the list is $u$ followed by the vertex list of $q$.

## Sources

- Mathlib at `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`, [SimpleGraph.Walk.support](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Combinatorics/SimpleGraph/Walk/Basic.lean#L121 "SimpleGraph.Walk.support").
