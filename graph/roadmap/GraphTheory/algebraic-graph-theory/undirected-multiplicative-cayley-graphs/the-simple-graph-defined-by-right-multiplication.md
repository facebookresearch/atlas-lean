# The simple graph defined by right multiplication by generators

Let $M$ be a set with a binary multiplication and let $S\subseteq M$. The multiplicative Cayley graph has vertex set $M$. Distinct vertices $u,v$ are adjacent if some $s\in S$ satisfies $us=v$ or $vs=u$. Associativity, inverses and generation of $M$ are not assumed. Empty $S$ gives an edgeless graph, and a product equal to its starting vertex does not produce a loop.

Source: Mathlib, [`SimpleGraph.mulCayley`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Combinatorics/SimpleGraph/Cayley.lean#L35 "SimpleGraph.mulCayley").
