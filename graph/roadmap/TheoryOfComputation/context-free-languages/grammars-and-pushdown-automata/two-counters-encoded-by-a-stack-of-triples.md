# Two counters encoded by a stack of triples

Let a stack have bottom symbol $\bot$ and other symbols $(x_1,x_2,2)\in\{1,2,3\}^2\times\{2\}$. For $i\in\{1,2,3\}$, let $k_i$ be the sum of the $i$-th coordinates of all symbols above $\bot$. The counter pair encoded by this stack is $(k_1-k_3,k_2-k_3)\in\mathbb Z^2$. The bottom-only stack encodes $(0,0)$, and different stacks may encode the same pair.

In the push mode of Carayol and Serre's automaton any one triple can be pushed. For $u,v\in\{-1,0,1\}$, pushing $(2+u,2+v,2)$ changes the represented pair by $(u,v)$. For example, $(3,1,2)$ increments the first counter and decrements the second.

## Depends on

- [Configuration graph of a deterministic real-time pushdown automaton](real-time-pushdown-configuration-graph.md)

## Proof depends on

None.

## Sources

- A. Carayol and O. Serre, [“Marking shortest paths on pushdown graphs does not preserve MSO decidability”](https://doi.org/10.1016/j.ipl.2016.04.015), *Information Processing Letters* 116 (2016), 638–643; [arXiv:1510.04000v2](https://arxiv.org/abs/1510.04000v2), §3, proof of Theorem 2, p. 7 (stack alphabet, coordinate sums and paired updates).
