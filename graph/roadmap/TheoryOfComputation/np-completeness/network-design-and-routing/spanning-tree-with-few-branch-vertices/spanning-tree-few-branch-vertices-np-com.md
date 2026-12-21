# SPANNING TREE WITH AT MOST K BRANCH VERTICES is NP-complete

The SPANNING TREE WITH AT MOST K BRANCH VERTICES decision problem lies in NP, and every decision problem in NP has a polynomial-time many-one reduction to it.

Instance: a graph `G = (V, E)` and a nonnegative integer `K`. Question: does `G` have a spanning tree with at most `K` branch vertices, that is, vertices of degree greater than two in the tree?

Here NP-complete means: in NP and NP-hard, that is, every decision problem in NP reduces to it by a polynomial-time many-one reduction.

The proof has two independent parts: [SPANNING TREE WITH AT MOST K BRANCH VERTICES belongs to NP](spanning-tree-few-branch-vertices-mem-np.md), and [SAT reduces to SPANNING TREE WITH AT MOST K BRANCH VERTICES](sat-dec-poly-many-one-red-spanning-tree.md), a reduction in the direction from SAT to this problem. Since SAT is NP-complete and NP-hardness transfers along polynomial-time many-one reductions, the reduction gives NP-hardness.

## Depends on

- [The SPANNING TREE WITH AT MOST K BRANCH VERTICES decision problem](spanning-tree-few-branch-vertices-dec.md)
- [NP-complete decision problems](../../../complexity-classes/mahaney-s-theorem/npcomplete.md)

## Proof depends on

- [SPANNING TREE WITH AT MOST K BRANCH VERTICES belongs to NP](spanning-tree-few-branch-vertices-mem-np.md)
- [SAT reduces to SPANNING TREE WITH AT MOST K BRANCH VERTICES](sat-dec-poly-many-one-red-spanning-tree.md)
- [Cook–Levin theorem](../../cook-levin/polynomial-time-verifier-for-sat/part-08/cook-levin-sat-np-complete.md)
- [NP-hardness transfers along reductions](../../satisfiability/boolean-satisfiability-optimization-and-non-tautology/3-satisfiability/np-hard-of-poly-many-one-red.md)

## Sources

- L. Gargano, M. Hammar, P. Hell, L. Stacho and U. Vaccaro, "Spanning spiders and light-splitting switches", Discrete Mathematics 285 (2004), 83-95, doi:10.1016/j.disc.2004.04.005 (Section 2).
