# Directed integer APSP on the restricted word RAM

Let $n,\kappa\in\mathbb N$. Use the [graph input convention](weighted-graph-input.md):
$n$ in cell $0$, then the directed adjacency matrix by rows, then the integer
weight matrix by rows, with zero for absent edges and absolute input bound
$n^\kappa$. In the associated extended-integer matrix $w$, only absent
edges have weight $+\infty$.

A walk from $s$ to $t$ is a vertex sequence starting at $s$ and ending at $t$
whose successive pairs have finite weight in $w$. Vertices may repeat. Its
weight is the sum of the edge weights, with the single-vertex sequence at $s$
representing the empty walk from $s$ to itself, of weight zero. The promise is
that **every closed walk has nonnegative weight**.

Accept and write the output immediately after the input, in row order of the
ordered pairs $(s,t)$, including the diagonal.

**Output convention for this definition.** For $0\le s,t<n$, put $q=ns+t$.
Store the reachability flag in cell $1+2n^2+2q$ and the distance in the next
cell, $2+2n^2+2q$.

- If there is a walk from $s$ to $t$, the flag is $1$. The distance must be
  the integer weight of such a walk and no greater than the weight of any
  walk from $s$ to $t$.
- Otherwise the flag is $0$ and the distance cell is unconstrained.

At $n=0$ the output is empty.

## Depends on

- [Restricted integer word RAM](restricted-integer-word-ram.md)
- [Adjacency and weight matrices](weighted-graph-input.md)
- [Finite-weight vertex paths](../../../../../ComputerScience/graph-algorithms/shortest-paths/floyd-warshall-algorithm/is-weighted-path.md)
- [Weight of a vertex path](../../../../../ComputerScience/graph-algorithms/shortest-paths/floyd-warshall-algorithm/path-weight.md)
- [Row-major packing of a square matrix](../../../../../ComputerScience/cryptography/privacy-preserving-machine-learning/row-major.md)

## Sources

- ATLAS, *Integer problems on the restricted word RAM*, paragraph 2, revision `98eed09c7e59`.
- Attainment under the promise: the Floyd–Warshall results on [unreachable pairs](../../../../../ComputerScience/graph-algorithms/shortest-paths/floyd-warshall-algorithm/floyd-warshall-distance-eq-top-iff.md), [realization of finite distances](../../../../../ComputerScience/graph-algorithms/shortest-paths/floyd-warshall-algorithm/floyd-warshall-distance-realized.md) and [minimality](../../../../../ComputerScience/graph-algorithms/shortest-paths/floyd-warshall-algorithm/floyd-warshall-distance-minimal.md) for $w$. The [negative cycles](../../../../../ComputerScience/graph-algorithms/shortest-paths/floyd-warshall-algorithm/is-negative-cycle.md) excluded by the minimality theorem are negative closed walks with no repeated vertex except at the ends.
- Problem: Josh Alman and Virginia Vassilevska Williams, [*Truly Subquadratic 3SUM and Truly Subcubic APSP via Triangles in Sparse Lopsided Graphs*](https://arxiv.org/abs/2610.06783v1), unrefereed preprint (2026), §3.4 (not read; unverified).
- Related APSP specification (the matrix indexing, flag values and cell addresses above are local conventions): anthropics/formal-math at `11b6c7e3c927df2658f513b6b68ea7f8929c62c5`, [`APSP`, `3sum-apsp/EndStatement.lean`, lines 69–137](https://github.com/anthropics/formal-math/blob/11b6c7e3c927df2658f513b6b68ea7f8929c62c5/3sum-apsp/EndStatement.lean#L69-L137) (not read; unverified).
