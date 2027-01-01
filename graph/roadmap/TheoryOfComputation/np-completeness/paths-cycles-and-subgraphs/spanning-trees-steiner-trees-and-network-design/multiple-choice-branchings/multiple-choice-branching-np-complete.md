# MULTIPLE CHOICE BRANCHING is NP-complete

The following decision problem is NP-complete: it belongs to NP, and every decision problem in NP has a polynomial-time many-one reduction to it. Given a directed graph on $\{0, \dots, n - 1\}$ without loops or repeated arcs, with positive arc weights, a partition of its arcs into classes and a positive integer $K$, decide whether some set of arcs of total weight at least $K$ is a branching (no directed cycle and no two arcs entering the same vertex) containing at most one arc from each class.

Here NP-complete means: in NP and NP-hard, that is, every decision problem in NP reduces to it by a polynomial-time many-one reduction.

The proof has two independent parts: [MULTIPLE CHOICE BRANCHING belongs to NP](multiple-choice-branching-mem-np.md), and [SAT reduces to MULTIPLE CHOICE BRANCHING](sat-dec-poly-many-one-red-multiple-choic.md), a reduction in the direction from SAT to this problem. Since SAT is NP-complete and NP-hardness transfers along polynomial-time many-one reductions, the reduction gives NP-hardness.

## Sources

- M. R. Garey and D. S. Johnson, *Computers and Intractability: A Guide to the Theory of NP-Completeness*, W. H. Freeman (1979), problem [ND11] MULTIPLE CHOICE BRANCHING (credited there to Garey and Johnson, unpublished; transformation from 3SAT).
