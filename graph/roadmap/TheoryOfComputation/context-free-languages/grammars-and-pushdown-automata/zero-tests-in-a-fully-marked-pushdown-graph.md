# Zero tests in a fully marked pushdown graph

There is a deterministic real-time pushdown automaton with a push mode in which any triple in $\{1,2,3\}^2\times\{2\}$ can be pushed above the bottom symbol. Write $k_i$ for the sum of the $i$-th components in the stack, ignoring the bottom symbol. In the fully marked configuration graph there are MSO formulas $Z_1(x)$ and $Z_2(x)$, each with one free vertex variable, that hold exactly at the push-mode configurations with $k_1=k_3$ and $k_2=k_3$, respectively. These are zero tests for the counters $k_1-k_3$ and $k_2-k_3$.

## Proof sketch

In Carayol and Serre's automaton, a switch from the push mode leads to one of three popping states $p_i$. Popping a triple via $p_i$ costs as many steps as its $i$-th component, so emptying the stack takes $k_i$ steps, followed by a step to the final state. The marked switches are exactly those attaining the minimum of the three sums.

Two marked switches to $p_1$ and $p_3$ expose equality, but an equality can be hidden when $k_2<k_1=k_3$. Along a path that pushes only $(2,3,2)$, the first and third sums increase equally and the second grows faster. The first zero test asks whether the two switches are marked either now or after such a path. This path condition is expressible in MSO. Interchanging the first two components gives the other test.

## Depends on

- [Two counters encoded by a stack of triples](two-counters-encoded-by-a-stack-of-triples.md)
- [Full shortest-path marking](full-shortest-path-marking.md)
- [MSO theory of an edge-labelled graph](mso-theory-of-an-edge-labelled-graph.md)

## Proof depends on

None.

## Sources

- A. Carayol and O. Serre, [“Marking shortest paths on pushdown graphs does not preserve MSO decidability”](https://doi.org/10.1016/j.ipl.2016.04.015), *Information Processing Letters* 116 (2016), 638–643; [arXiv:1510.04000v2](https://arxiv.org/abs/1510.04000v2), §3, proof of Theorem 2, pp. 7–8 (three popping speeds and the two unary zero tests).
