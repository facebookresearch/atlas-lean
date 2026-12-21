# TREE t-SPANNER is NP-complete for every fixed t ≥ 4

For every natural number $t$ with $4 \le t$, the [TREE t-SPANNER decision problem](tree-tspanner-dec.md) with parameter $t$ lies in NP, and every decision problem in NP has a polynomial-time many-one reduction to it.

Instance: a graph $G = (V, E)$. Question: does $G$ have a tree $t$-spanner, i.e. a spanning tree $T$ of $G$ with $d_T(u, v) \le t \cdot d_G(u, v)$ for all $u, v \in V$?

Here NP-complete means: in NP and NP-hard, that is, every decision problem in NP reduces to it by a polynomial-time many-one reduction.

The proof has two independent parts: [TREE t-SPANNER belongs to NP for every fixed integer `t ≥ 4`](tree-tspanner-mem-np.md), and [SAT reduces to TREE t-SPANNER for every fixed integer `t ≥ 4`](sat-dec-poly-many-one-red-tree-tspanner.md), a reduction in the direction from SAT to this problem. Since SAT is NP-complete and NP-hardness transfers along polynomial-time many-one reductions, the reduction gives NP-hardness.

## Depends on

- [The TREE t-SPANNER decision problem](tree-tspanner-dec.md)
- [NP-complete decision problems](../../../complexity-classes/mahaney-s-theorem/npcomplete.md)

## Proof depends on

- [TREE t-SPANNER belongs to NP for every fixed integer `t ≥ 4`](tree-tspanner-mem-np.md)
- [SAT reduces to TREE t-SPANNER for every fixed integer `t ≥ 4`](sat-dec-poly-many-one-red-tree-tspanner.md)
- [Cook–Levin theorem](../../cook-levin/polynomial-time-verifier-for-sat/part-08/cook-levin-sat-np-complete.md)
- [NP-hardness transfers along reductions](../../satisfiability/boolean-satisfiability-optimization-and-non-tautology/3-satisfiability/np-hard-of-poly-many-one-red.md)

## Sources

- L. Cai and D. G. Corneil, "Tree spanners", SIAM Journal on Discrete Mathematics 8 (1995), 359-387, doi:10.1137/S0895480192237403.
- I. Papoutsakis, "Tree spanners of bounded degree graphs", arXiv:1503.06822 (Section 1: the attribution of NP-completeness for each $t \ge 4$ to Cai and Corneil, and Definition 1 of a tree $t$-spanner).
