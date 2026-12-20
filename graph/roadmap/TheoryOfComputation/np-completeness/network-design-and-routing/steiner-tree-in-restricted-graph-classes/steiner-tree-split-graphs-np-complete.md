# STEINER TREE IN SPLIT GRAPHS is NP-complete

The STEINER TREE IN SPLIT GRAPHS decision problem lies in NP, and every decision problem in NP has a polynomial-time many-one reduction to it.

Instance: a connected split graph `G = (V, E)` (its vertex set partitions into a clique and an independent set), a terminal set `R ⊆ V`, and a nonnegative integer `K` (`K = 0` is allowed). Question: is there a subtree of `G` containing every vertex of `R` with at most `K` edges?

Here NP-complete means: in NP and NP-hard, that is, every decision problem in NP reduces to it by a polynomial-time many-one reduction.

The proof has two independent parts: [STEINER TREE IN SPLIT GRAPHS belongs to NP](steiner-tree-split-graphs-mem-np.md), and [SAT reduces to STEINER TREE IN SPLIT GRAPHS](sat-dec-poly-many-one-red-steiner-tree-s.md), a reduction in the direction from SAT to this problem. Since SAT is NP-complete and NP-hardness transfers along polynomial-time many-one reductions, the reduction gives NP-hardness.

## Depends on

- [The STEINER TREE IN SPLIT GRAPHS decision problem](steiner-tree-split-graphs-dec.md)
- [NP-complete decision problems](../../../complexity-classes/mahaney-s-theorem/npcomplete.md)

## Proof depends on

- [STEINER TREE IN SPLIT GRAPHS belongs to NP](steiner-tree-split-graphs-mem-np.md)
- [SAT reduces to STEINER TREE IN SPLIT GRAPHS](sat-dec-poly-many-one-red-steiner-tree-s.md)
- [Cook–Levin theorem](../../cook-levin/polynomial-time-verifier-for-sat/part-08/cook-levin-sat-np-complete.md)
- [NP-hardness transfers along reductions](../../satisfiability/boolean-satisfiability-optimization-and-non-tautology/3-satisfiability/np-hard-of-poly-many-one-red.md)

## Sources

- K. White, M. Farber and W. Pulleyblank, "Steiner trees, connected domination and strongly chordal graphs", Networks 15 (1985), 109-124, doi:10.1002/net.3230150109.
- recorded in M. Illuri, P. Renjith and N. Sadagopan, "Complexity of Steiner tree in split graphs - dichotomy results", arXiv:1511.01668 (2016), abstract.
