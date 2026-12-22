# STEINER TREE IN CHORDAL BIPARTITE GRAPHS is NP-complete

The STEINER TREE IN CHORDAL BIPARTITE GRAPHS decision problem lies in NP, and every decision problem in NP has a polynomial-time many-one reduction to it.

Instance: a chordal bipartite graph `G = (V, E)` (bipartite, and every cycle of length at least `6` has a chord), a terminal set `R ⊆ V`, and a positive integer `K`. Question: is there a subtree of `G` containing every vertex of `R` with at most `K` vertices?

Here NP-complete means: in NP and NP-hard, that is, every decision problem in NP reduces to it by a polynomial-time many-one reduction.

The proof has two independent parts: [STEINER TREE IN CHORDAL BIPARTITE GRAPHS belongs to NP](steiner-tree-chordal-bipartite-mem-np.md), and [SAT reduces to STEINER TREE IN CHORDAL BIPARTITE GRAPHS](sat-dec-poly-many-one-red-steiner-tree-c.md), a reduction in the direction from SAT to this problem. Since SAT is NP-complete and NP-hardness transfers along polynomial-time many-one reductions, the reduction gives NP-hardness.

## Depends on

- [The STEINER TREE IN CHORDAL BIPARTITE GRAPHS decision problem](steiner-tree-chordal-bipartite-dec.md)
- [NP-complete decision problems](../../../complexity-classes/mahaney-s-theorem/npcomplete.md)

## Proof depends on

- [STEINER TREE IN CHORDAL BIPARTITE GRAPHS belongs to NP](steiner-tree-chordal-bipartite-mem-np.md)
- [SAT reduces to STEINER TREE IN CHORDAL BIPARTITE GRAPHS](sat-dec-poly-many-one-red-steiner-tree-c.md)
- [Cook–Levin theorem](../../cook-levin/polynomial-time-verifier-for-sat/part-08/cook-levin-sat-np-complete.md)
- [NP-hardness transfers along reductions](../../satisfiability/boolean-satisfiability-optimization-and-non-tautology/3-satisfiability/np-hard-of-poly-many-one-red.md)

## Sources

- H. Müller and A. Brandstädt, "The NP-completeness of Steiner tree and dominating set for chordal bipartite graphs", Theoretical Computer Science 53 (1987), 257-265, doi:10.1016/0304-3975(87)90067-3.
