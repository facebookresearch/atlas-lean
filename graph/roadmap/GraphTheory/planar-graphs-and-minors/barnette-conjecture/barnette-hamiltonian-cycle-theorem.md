# Hamiltonian cycle in a cubic bipartite three-connected planar graph

Every finite simple graph $G$ that is 3-regular (every vertex has exactly three neighbours), bipartite, [planar](crossing-free-plane-embedding.md) and [three-vertex-connected](three-vertex-connected-graph.md) has a [Hamiltonian cycle](hamiltonian-cycle-of-a-finite-graph.md): a single closed walk that is a cycle through every vertex exactly once, not merely a spanning subgraph all of whose vertices have degree two.

## Remarks

The source's claims beyond the statement above. The paper's Corollary 7.1: "For every graph $G$ satisfying Theorem 1.1 and every edge $e\in E(G)$, there is a Hamiltonian cycle of $G$ avoiding $e$."

**Status.** The statement is Barnette's conjecture; the paper's abstract says "We prove Barnette's conjecture: every finite simple cubic bipartite planar 3-vertex-connected graph has a Hamiltonian cycle". The paper is an unrefereed preprint. The Lean statement `OAI.Barnette.main` of the source repository has a proof in the solution module `OAI.Combinatorics.Hamiltonian.Main`, and the repository's comparator configuration for it permits only the axioms `propext`, `Quot.sound` and `Classical.choice`; the modules that solution imports, read on 2026-12-12, contain no `sorry`, `axiom`, `native_decide` or `unsafe`, and import only Mathlib and each other.

## Depends on

- [Crossing-free plane embedding and planar graphs](crossing-free-plane-embedding.md)
- [Three-vertex-connected finite simple graph](three-vertex-connected-graph.md)
- [Hamiltonian cycle of a finite simple graph](hamiltonian-cycle-of-a-finite-graph.md)

## Proof depends on

- [A connected plane graph has a realizing network with an exact dual](plane-embeddings-have-exact-duals.md)
- [Cuts of a three-vertex-connected network have at least three edges](cuts-of-three-vertex-connected-networks.md)
- [A cubic bipartite graph has at least six vertices](cubic-bipartite-graphs-have-six-vertices.md)
- [A Hamiltonian cycle from an exact dual](hamiltonian-cycle-from-an-exact-dual.md)

## Sources

- [Claimed statement: `OAI.Barnette.main`](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/ComparatorChallenges/BarnetteHamiltonian.lean#L41-L48) and its [comparator configuration](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/ComparatorChallenges/BarnetteHamiltonian.json).
- [Formalization scope](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/docs/180.md).
- [The proof `OAI.Barnette.main`](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/OAI/Combinatorics/Hamiltonian/Main.lean#L47-L82).
- Paper, Theorem 1.1 and its proof in Section 7: the unrefereed preprint [Paired states and Hamiltonian cycles in cubic bipartite planar graphs](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/preprints/Paired-states-and-Hamiltonian-cycles-in-cubic-bipartite-planar-graphs-September-24-2026/paper.pdf).
