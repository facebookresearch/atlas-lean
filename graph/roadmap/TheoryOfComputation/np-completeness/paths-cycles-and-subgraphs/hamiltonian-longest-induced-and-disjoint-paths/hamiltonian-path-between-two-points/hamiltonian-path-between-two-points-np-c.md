# HAMILTONIAN PATH BETWEEN TWO POINTS is NP-complete

The decision problem HAMILTONIAN PATH BETWEEN TWO POINTS belongs to NP, and every decision
problem in NP has a polynomial-time many-one reduction to it.

Here NP-complete means: in NP and NP-hard, that is, every decision problem in NP reduces to it by a polynomial-time many-one reduction.

The proof has two independent parts: [HAMILTONIAN PATH BETWEEN TWO POINTS belongs to NP](hamiltonian-path-between-two-points-mem.md), and [VERTEX COVER reduces to HAMILTONIAN PATH BETWEEN TWO POINTS](vertex-cover-dec-poly-many-one-red-hamil.md), a reduction in the direction from VERTEX COVER to this problem. Since VERTEX COVER is NP-complete and NP-hardness transfers along polynomial-time many-one reductions, the reduction gives NP-hardness.

## Depends on

- [HAMILTONIAN PATH BETWEEN TWO POINTS as a decision problem](hamiltonian-path-between-two-points-dec.md)
- [NP-complete decision problems](../../../../complexity-classes/mahaney-s-theorem/npcomplete.md)

## Proof depends on

- [HAMILTONIAN PATH BETWEEN TWO POINTS belongs to NP](hamiltonian-path-between-two-points-mem.md)
- [VERTEX COVER reduces to HAMILTONIAN PATH BETWEEN TWO POINTS](vertex-cover-dec-poly-many-one-red-hamil.md)
- [VERTEX-COVER (exact size $k$) is NP-complete](../../../graph-covering-and-domination/cliques-independent-sets-and-bicliques/clique-independent-set-and-vertex-cover/part-08/vertex-cover-dec-np-complete.md)
- [NP-hardness transfers along reductions](../../../satisfiability/boolean-satisfiability-optimization-and-non-tautology/3-satisfiability/np-hard-of-poly-many-one-red.md)

## Sources

- M. R. Garey and D. S. Johnson, *Computers and Intractability: A Guide to the Theory of NP-Completeness*, W. H. Freeman (1979), problem [GT39] HAMILTONIAN PATH, comment, and Section 3.1.4, p. 60 (HAMILTONIAN PATH BETWEEN TWO POINTS, by a modification of the transformation from VERTEX COVER to HAMILTONIAN CIRCUIT).
- R. M. Karp, "Reducibility among combinatorial problems", in *Complexity of Computer Computations* (R. E. Miller and J. W. Thatcher, eds.), Plenum Press (1972), 85-103, doi:10.1007/978-1-4684-2001-2_9.
