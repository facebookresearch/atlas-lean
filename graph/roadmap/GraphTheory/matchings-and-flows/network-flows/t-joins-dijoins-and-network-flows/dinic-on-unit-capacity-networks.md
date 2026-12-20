# Dinic's algorithm on unit-capacity networks (Even–Tarjan)

Let $N = (V, A, c, s, t)$ be a simple directed network (no parallel arcs) with $n = |V|$, $m = |A|$, $s \ne t$, and unit capacities $c \equiv 1$. Then Dinic's algorithm runs in $O(m \min(n^{2/3}, m^{1/2}))$ time. If moreover every vertex other than $s$ and $t$ has in-degree at most $1$ or out-degree at most $1$, as in the network of a bipartite matching problem, it runs in $O(m \sqrt{n})$ time.

## Proof idea

On unit-capacity networks a phase takes $O(m)$ time. After $k$ phases the residual distance from $s$ to $t$ exceeds $k$, which forces either a cut of at most $m/k$ arcs, so at most $m/k$ further units of flow and phases remain (balancing at $k = \sqrt{m}$ gives $O(m^{3/2})$), or two adjacent levels of size at most $n/k$ with at most $(n/k)^2$ arcs between them (balancing at $k = n^{2/3}$ gives $O(m n^{2/3})$). When inner vertices have in- or out-degree at most $1$, flows are vertex-disjoint paths and a level of size at most $n/k$ bounds the remaining flow by $n/k$, so $k = \sqrt{n}$ gives $O(m \sqrt{n})$.

## Depends on

- [Dinic's algorithm runs in $O(n^2 m)$ time](dinic-blocking-flow-complexity.md)

## Proof depends on

- [Dinitz phase lemma](../../../../ComputerScience/graph-algorithms/spanning-trees-flows-matchings/blocking-flows-and-push-relabel/dinitz-phase-lemma.md)

## Sources

- S. Even and R. E. Tarjan, "Network flow and testing graph connectivity", *SIAM Journal on Computing* 4(4) (1975), 507–518, Theorems 1–3, <https://doi.org/10.1137/0204043>
- E. A. Dinic, "Algorithm for solution of a problem of maximum flow in a network with power estimation", *Soviet Mathematics Doklady* 11 (1970), 1277–1280.
