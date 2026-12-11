# Recursive circuits from a seven-term decomposition

For every field $F$ there is one list
of at most seven rank-one trilinear terms on $2 \times 2$ matrix coordinates such that, for every
$k \in \mathbb{N}$, its recursive circuit at level $k$ computes the product of two
$2^k \times 2^k$ matrices over $F$ and its size $C(k)$ satisfies
$C(k) + 168 \cdot 4^k \le 169 \cdot 7^k$.

These constants count the dense encoder and decoder of `recursiveCircuit`, which charge every
coordinate pair; Strassen's algorithm, which uses the sparsity of its sums, needs fewer
operations.

## Sources

- [S1969] for the seven products.
