# The simple cycle graph on n vertices

For a natural number $n$, the cycle graph has vertices $0,\ldots,n-1$. When $n\ge2$, vertices are adjacent precisely when their difference is $1$ or $-1$ modulo $n$. For $n=0$ or $1$ the graph has no edges; for $n=2$ the two vertices share just one edge, not a pair of parallel edges.

Source: Mathlib, [`SimpleGraph.cycleGraph`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Combinatorics/SimpleGraph/CycleGraph.lean#L30 "SimpleGraph.cycleGraph").
