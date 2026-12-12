# Finite bond and site failure comparison

On a finite undirected simple graph, fix either independent bond percolation with an opening probability in $[0,1]$ for each edge, or independent site percolation with an opening probability in $[0,1]$ for each vertex. A bond path needs open edges; a site path needs open vertices, including its endpoints even when the path has length zero. Write $x\leftrightarrow S$ for an open path from $x$ to a vertex of $S$.

Let $o$ be a vertex and $A,T$ be vertex subsets. If $b\ge0$ and $\mathbb P(a\leftrightarrow T)\ge 1-b$ for every $a\in A$, then

$$
\mathbb P(o\leftrightarrow A,\ o\not\leftrightarrow T)\le b.
$$

The empty $A$ gives a zero left-hand side. Probabilities zero and one are included, so the statement also applies to the remaining product law after fixing a deterministic set of bits.

## Depends on

- None.

## Proof depends on

- [Finite hyperedge connection comparison](hyperedge-connection-comparison.md)

## Sources

- [Hyperedge failure comparison for the edge reduction](https://github.com/openai/math/blob/fd4aeeb2ee4fc729c18d98444fed42fd0529eeeb/lean/OAI/Probability/CriticalZ3/HyperedgeComparison.lean#L1718-L1733), and [the site failure statement](https://github.com/openai/math/blob/fd4aeeb2ee4fc729c18d98444fed42fd0529eeeb/lean/OAI/Probability/CriticalZ3/HyperedgeComparison.lean#L1879-L1886).
- [Public `CriticalZ3` verification record](https://github.com/carlostoledo1891/cert-machine/blob/250a6ce116bcb511254582ec10ee91667dfb8a8c/certs/openai-math-kernel.json), for the fixed Lean solution; run 38017370880 records acceptance by Lean and nanoda.
- [Critical bond and site percolation on the cubic lattice](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/preprints/Critical-bond-and-site-percolation-on-the-cubic-lattice-September-24-2026/paper.pdf) (September 24, 2026 preprint), §2, Corollary 2.3 (stated for $b\in[0,1]$).
