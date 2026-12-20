# SEQUENCING TO MINIMIZE TARDY TASKS is NP-complete

The decision problem SEQUENCING TO MINIMIZE TARDY TASKS belongs to NP, and every decision problem in NP has a polynomial-time many-one reduction to it.

Here NP-complete means: in NP and NP-hard, that is, every decision problem in NP reduces to it by a polynomial-time many-one reduction.

The proof has two independent parts: [SEQUENCING TO MINIMIZE TARDY TASKS belongs to NP](part-02/sequencing-to-minimize-tardy-tasks-mem-n.md), and [CLIQUE reduces to SEQUENCING TO MINIMIZE TARDY TASKS](part-02/clique-dec-poly-many-one-red-sequencing.md), a reduction in the direction from CLIQUE to this problem. Since CLIQUE is NP-complete and NP-hardness transfers along polynomial-time many-one reductions, the reduction gives NP-hardness.

## Depends on

- [SEQUENCING TO MINIMIZE TARDY TASKS as a decision problem](sequencing-to-minimize-tardy-tasks-dec.md)
- [NP-complete decision problems](../../../complexity-classes/mahaney-s-theorem/npcomplete.md)

## Proof depends on

- [SEQUENCING TO MINIMIZE TARDY TASKS belongs to NP](part-02/sequencing-to-minimize-tardy-tasks-mem-n.md)
- [CLIQUE reduces to SEQUENCING TO MINIMIZE TARDY TASKS](part-02/clique-dec-poly-many-one-red-sequencing.md)
- [CLIQUE is NP-complete](../../graph-covering-and-domination/cliques-independent-sets-and-bicliques/clique-independent-set-and-vertex-cover/part-08/clique-dec-np-complete.md)
- [NP-hardness transfers along reductions](../../satisfiability/boolean-satisfiability-optimization-and-non-tautology/3-satisfiability/np-hard-of-poly-many-one-red.md)

## Sources

- M. R. Garey and D. S. Johnson, *Computers and Intractability: A Guide to the Theory of NP-Completeness*, W. H. Freeman (1979), problem [SS2] SEQUENCING TO MINIMIZE TARDY TASKS, and Section 3.2.3, Theorem 3.10, p. 73 (MINIMUM TARDINESS SEQUENCING, transformation from CLIQUE).
- J. K. Lenstra and A. H. G. Rinnooy Kan, "Complexity results for scheduling chains on a single machine", European Journal of Operational Research 4 (1980), 270-275, doi:10.1016/0377-2217(80)90111-3, Theorem 1.
