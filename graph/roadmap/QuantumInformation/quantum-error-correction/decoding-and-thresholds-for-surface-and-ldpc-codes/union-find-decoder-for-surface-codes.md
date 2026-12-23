# Union-Find decoder for surface codes and almost-linear decoding complexity

The Delfosse–Nickerson Union-Find decoder grows odd-parity syndrome clusters into a spanning forest and solves the resulting erasure problem by peeling; on the distance-$d$ toric code of $n$ qubits, it corrects every combination of $t$ erasures and $s$ Pauli errors with $t + 2s < d$ in worst-case time $O(n\,\alpha(n))$, where $\alpha$ is the inverse Ackermann function.

Let $\mathcal{C}$ be a toric surface code of distance $d \ge 2$ on $n$ physical qubits, and let a qubit error pattern consist of a known set of $t \ge 0$ erased qubits together with $s \ge 0$ unknown $X$ (or $Z$) Pauli errors on the remaining qubits. The source states that the decoder generalizes to surface codes with boundaries, such as the planar surface code, where a cluster can also become valid by merging with a rough boundary; its definition of the surface code, its proof of Theorem 1 and its simulations are on the torus.

(Delfosse–Nickerson 2021, Theorem 1, Section 4 and Table 1)

**(1) Combined erasure and Pauli error correction guarantee.** Starting from the syndrome vertices and erased edges, the Union-Find decoder first performs *syndrome validation*, growing odd-parity clusters by half-edge steps and merging colliding clusters via a disjoint-set Union-Find data structure until every connected component has even syndrome parity, and then applies the linear-time *peeling decoder* once, on a spanning forest of the validated clusters. Whenever

$$
t + 2 s < d,
$$

the decoder is guaranteed to return a correction operator equivalent to the true error up to stabilizers (in particular, correcting every pure Pauli error of weight $s \le \lfloor (d - 1)/2 \rfloor$ and every pure erasure of weight $t \le d - 1$).

**(2) Almost-linear worst-case time complexity.** Implementing cluster merges and parity tracking with path compression and union by rank processes all $O(n)$ edges and syndrome checks in worst-case time $O(n\,\alpha(n))$, where $\alpha(n)$ is the inverse Ackermann function; for comparison, minimum-weight perfect matching has worst-case complexity between $O(n^3)$ and $O(n^7)$, depending on the implementation. In numerical simulations of phase-flip errors on the toric code, the Union-Find decoder's thresholds are close to those of minimum-weight perfect matching: $9.9\%$ against $10.3\%$ with perfect syndrome measurement, and $2.6\%$ against $2.9\%$ with faulty syndrome measurement.

## Depends on

- [Planar surface code](../topological-codes/planar-surface-code.md)
- [Toric code](../topological-codes/toric-code.md)
- [Tarjan–van Leeuwen bound for union by rank with path compression](../../../ComputerScience/data-structures/disjoint-sets-and-dynamic-trees/disjoint-set-data-structure/run-empty-cost-le-inverse-ackermann.md)

## Proof depends on

- [Toric code](../topological-codes/toric-code.md)
- [Tarjan–van Leeuwen bound for union by rank with path compression](../../../ComputerScience/data-structures/disjoint-sets-and-dynamic-trees/disjoint-set-data-structure/run-empty-cost-le-inverse-ackermann.md)

## Sources

- N. Delfosse and N. H. Nickerson, *Almost-linear time decoding algorithm for topological codes*, Quantum 5 (2021), 595, Algorithm 1 (Section 2), Theorem 1 (Section 3), Section 4, and the introduction with Table 1 (arXiv:1709.06218v3). <https://doi.org/10.22331/q-2021-12-02-595>
