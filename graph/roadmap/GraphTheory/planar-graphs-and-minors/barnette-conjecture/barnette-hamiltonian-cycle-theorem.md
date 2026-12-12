# Barnette's conjecture on Hamiltonian cycles in cubic bipartite planar graphs, as a statement

This is the statement that every finite simple graph $G$ that is 3-regular (every vertex has exactly three neighbours), bipartite, [planar](crossing-free-plane-embedding.md) and [3-vertex-connected](../../paths-cycles-connectivity/vertex-connectivity/is-vertex-connected.md) (the case $k=3$) has a [Hamiltonian cycle](hamiltonian-cycle-of-a-finite-graph.md): a single closed walk that is a cycle through every vertex exactly once, not merely a spanning subgraph all of whose vertices have degree two.

This is Barnette's conjecture, which Alt, Payne, Schmidt and Wood (2016) state as "Every cubic 3-connected planar bipartite graph is Hamiltonian", attributing it to Barnette (1969). As of 12 December 2026, a proof has been claimed in an OpenAI preprint, *Paired states and Hamiltonian cycles in cubic bipartite planar graphs* (September 24, 2026), Theorem 1.1. The openai/math repository at commit 3344da59 states the result in Lean as `OAI.Barnette.main`, with a Comparator configuration that permits only the axioms `propext`, `Quot.sound` and `Classical.choice`; the repository's formalization catalogue marks its review `unchecked`, and the repository documents no run of that check.

## Remarks

The source's claims beyond the statement above. The paper's Corollary 7.1: "For every graph $G$ satisfying Theorem 1.1 and every edge $e\in E(G)$, there is a Hamiltonian cycle of $G$ avoiding $e$." The source is an unrefereed preprint.

## Depends on

- [Crossing-free plane embedding and planar graphs](crossing-free-plane-embedding.md)
- [$k$-vertex-connected graph](../../paths-cycles-connectivity/vertex-connectivity/is-vertex-connected.md)
- [Hamiltonian cycle of a finite simple graph](hamiltonian-cycle-of-a-finite-graph.md)

## Sources

- H. Alt, M. S. Payne, J. M. Schmidt and D. R. Wood, *Thoughts on Barnette's conjecture*, Australasian Journal of Combinatorics 64(2) (2016), 354–365, p. 355: "Conjecture (Barnette [3]). Every cubic 3-connected planar bipartite graph is Hamiltonian.", where [3] is D. W. Barnette, Conjecture 5, in W. T. Tutte, ed., *Recent Progress in Combinatorics*, Proc. 3rd Waterloo Conf. Combinatorics, vol. 3 (1969), p. 343 (as cited there).
- Formal development in openai/math at commit 3344da59: [`OAI.Barnette.main`](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/ComparatorChallenges/BarnetteHamiltonian.lean#L41-L48), its [Comparator configuration](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/ComparatorChallenges/BarnetteHamiltonian.json), the [formalization scope](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/docs/180.md), the [solution](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/OAI/Combinatorics/Hamiltonian/Main.lean#L47-L82) and the [formalization catalogue](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/formalization.yaml).
- OpenAI, *Paired states and Hamiltonian cycles in cubic bipartite planar graphs* (September 24, 2026), Theorem 1.1 and Corollary 7.1, [paper](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/preprints/Paired-states-and-Hamiltonian-cycles-in-cubic-bipartite-planar-graphs-September-24-2026/paper.pdf). The source is an unrefereed preprint.
