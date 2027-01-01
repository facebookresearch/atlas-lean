# A walk in a simple graph

Let $G$ be a simple graph on a set $V$, not necessarily finite. For $u,v\in V$, a **walk** from $u$ to $v$ is a finite sequence of vertices beginning at $u$ and ending at $v$ with adjacent consecutive entries. Vertices and edges may repeat.

The constructors are the walk consisting of $u$ alone, from $u$ to itself, and the walk obtained from a walk from $w$ to $v$ by putting $u$ at the front when $u$ and $w$ are adjacent.

## Sources

- Mathlib at `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`, [SimpleGraph.Walk](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Combinatorics/SimpleGraph/Walk/Basic.lean#L54 "SimpleGraph.Walk").
