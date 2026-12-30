# Bodlaender's linear-time FPT algorithm for treewidth

For every integer $k \ge 0$, deciding whether an $n$-vertex graph $G$ has $\operatorname{tw}(G) \le k$ and constructing a tree decomposition of width at most $k$ runs in deterministic linear FPT time $2^{O(k^3)} n$.

## Statement

There exists a deterministic algorithm that, given a finite graph $G = (V, E)$ on $n = |V|$ vertices and an integer $k \ge 0$, runs in time $2^{O(k^3)} n$ and either outputs a tree decomposition of $G$ of width at most $k$ or correctly certifies that $\operatorname{tw}(G) > k$.

## Depends on

- [Tree-decomposition](../../../GraphTheory/planar-graphs-and-minors/tree-width/tree-decomposition.md)
- [Tree-width at most $k$](../../../GraphTheory/planar-graphs-and-minors/tree-width/has-treewidth-at-most.md)
- [Fixed-parameter tractable problems](../../complexity-classes/parameterized-complexity/fpt.md)

## Proof depends on

- [Tree-decomposition](../../../GraphTheory/planar-graphs-and-minors/tree-width/tree-decomposition.md)
- [Tree-width at most $k$](../../../GraphTheory/planar-graphs-and-minors/tree-width/has-treewidth-at-most.md)
- [Fixed-parameter tractable problems](../../complexity-classes/parameterized-complexity/fpt.md)
- [Edge-density filter in Bodlaender's algorithm](bodlaender-edge-density-filter.md)
- [Large matching or improved graph recursion in Bodlaender's algorithm](bodlaender-matching-or-improved-graph-recursion.md)
- [Bodlaender–Kloks dynamic programming in Bodlaender's algorithm](bodlaender-kloks-dynamic-programming.md)
- [Linear recurrence in Bodlaender's algorithm](bodlaender-linear-recurrence.md)

## Background

- [Bodlaender–Drange–Dregi–Fomin–Lokshtanov–Pilipczuk: a 2^{O(k)} n time 5-approximation for treewidth](../../complexity-classes/catalytic-space-and-tree-evaluation/treewidth-approximation-and-dynamic-treewidth/bodlaender-et-al-5-approximation-treewidth.md): Single-exponential $2^{O(k)} n$ time $5$-approximation for treewidth.
- [Korhonen–Lokshtanov: exact treewidth in time 2^{O(k^2)} n^{O(1)}](../../complexity-classes/catalytic-space-and-tree-evaluation/treewidth-approximation-and-dynamic-treewidth/korhonen-lokshtanov-exact-treewidth.md): Improved $2^{O(k^2)} n^{O(1)}$ exact treewidth algorithm.

## Sources

- H. L. Bodlaender, "A linear-time algorithm for finding tree-decompositions of small treewidth", *SIAM Journal on Computing* 25(6):1305–1317, 1996, Theorem 1.1, [https://doi.org/10.1137/S0097539793251219](https://doi.org/10.1137/S0097539793251219).
