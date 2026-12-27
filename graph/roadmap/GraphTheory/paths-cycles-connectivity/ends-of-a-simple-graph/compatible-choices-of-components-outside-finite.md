# Compatible choices of components outside finite vertex sets

An end of a simple graph $G$ chooses, for each finite set $K$ of vertices, one connected component of the subgraph induced outside $K$. The choices must be compatible: if $K\subseteq L$, the component chosen outside $L$ lies in the component chosen outside $K$. Mathlib defines the set of ends to consist of all such choices. A finite graph, including the graph on no vertices, has no ends: taking $K$ to be its whole vertex set leaves no component to choose.

Source: Mathlib, [`SimpleGraph.«end»`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Combinatorics/SimpleGraph/Ends/Defs.lean#L272 "SimpleGraph.«end»").
