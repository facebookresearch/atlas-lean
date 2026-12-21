# UNIT-LENGTH TREE EMBEDDING IN THE GRID is NP-complete

The UNIT-LENGTH TREE EMBEDDING IN THE GRID decision problem lies in NP, and every decision problem in NP has a polynomial-time many-one reduction to it.

Instance: a tree `T`. Question: can `T` be embedded in the infinite square grid with all edges of unit length, that is, is `T` isomorphic to a subgraph of the grid (a *partial grid graph*)?

Here NP-complete means: in NP and NP-hard, that is, every decision problem in NP reduces to it by a polynomial-time many-one reduction.

The proof has two independent parts: [UNIT-LENGTH TREE EMBEDDING IN THE GRID belongs to NP](unit-length-tree-grid-embedding-mem-np.md), and [SAT reduces to UNIT-LENGTH TREE EMBEDDING IN THE GRID](sat-dec-poly-many-one-red-unit-length-tr.md), a reduction in the direction from SAT to this problem. Since SAT is NP-complete and NP-hardness transfers along polynomial-time many-one reductions, the reduction gives NP-hardness.

## Depends on

- [The UNIT-LENGTH TREE EMBEDDING IN THE GRID decision problem](unit-length-tree-grid-embedding-dec.md)
- [NP-complete decision problems](../../../complexity-classes/mahaney-s-theorem/npcomplete.md)

## Proof depends on

- [UNIT-LENGTH TREE EMBEDDING IN THE GRID belongs to NP](unit-length-tree-grid-embedding-mem-np.md)
- [SAT reduces to UNIT-LENGTH TREE EMBEDDING IN THE GRID](sat-dec-poly-many-one-red-unit-length-tr.md)
- [Cook–Levin theorem](../../cook-levin/polynomial-time-verifier-for-sat/part-08/cook-levin-sat-np-complete.md)
- [NP-hardness transfers along reductions](../../satisfiability/boolean-satisfiability-optimization-and-non-tautology/3-satisfiability/np-hard-of-poly-many-one-red.md)

## Sources

- S. N. Bhatt and S. S. Cosmadakis, "The complexity of minimizing wire lengths in VLSI layouts", Information Processing Letters 25 (1987), 263-267, doi:10.1016/0020-0190(87)90173-6.
- V. G. P. de Sá, G. D. da Fonseca, R. C. S. Machado and C. M. H. de Figueiredo, "Complexity dichotomy on partial grid recognition", Theoretical Computer Science 412 (2011), 2370-2379, doi:10.1016/j.tcs.2011.01.018.
