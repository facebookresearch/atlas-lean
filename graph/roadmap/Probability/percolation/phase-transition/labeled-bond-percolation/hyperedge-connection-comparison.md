# Finite hyperedge connection comparison

Let $V$ be a finite vertex set, $E$ a finite set of labels, and $H_e\subseteq V$ the hyperedge of label $e\in E$. Distinct labels have independent open bits even if they carry the same vertex set; the opening probabilities $p_e$ may vary in $[0,1]$. Connect vertices by finite chains of open hyperedges, allowing the length-zero connection of a vertex to itself. Write $x\leftrightarrow S$ for connection to at least one vertex of $S\subseteq V$.

For $o\in V$, $A,T\subseteq V$ and any $b\in\mathbb R$ with $\mathbb P(a\leftrightarrow T)\ge b$ for every $a\in A$, one has

$$
b\,\mathbb P(o\leftrightarrow A)\le\mathbb P(o\leftrightarrow A,\ o\leftrightarrow T).
$$

This formulation allows $A=\varnothing$; both sides then vanish.

## Depends on

- None.

## Proof depends on

- None.

## Sources

- [Hyperedge adjacency and reachability](https://github.com/openai/math/blob/fd4aeeb2ee4fc729c18d98444fed42fd0529eeeb/lean/OAI/Probability/CriticalZ3/HyperedgeComparison.lean#L15-L31) and [`HyperedgeComparison.joint_comparison`](https://github.com/openai/math/blob/fd4aeeb2ee4fc729c18d98444fed42fd0529eeeb/lean/OAI/Probability/CriticalZ3/HyperedgeComparison.lean#L1653-L1657).
- [Public `CriticalZ3` verification record](https://github.com/carlostoledo1891/cert-machine/blob/250a6ce116bcb511254582ec10ee91667dfb8a8c/certs/openai-math-kernel.json), for the fixed Lean solution; run 38017370880 records acceptance by Lean and nanoda.
- [Critical bond and site percolation on the cubic lattice](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/preprints/Critical-bond-and-site-percolation-on-the-cubic-lattice-September-24-2026/paper.pdf) (September 24, 2026 preprint), §2, Proposition 2.1 (nonempty relay set).
