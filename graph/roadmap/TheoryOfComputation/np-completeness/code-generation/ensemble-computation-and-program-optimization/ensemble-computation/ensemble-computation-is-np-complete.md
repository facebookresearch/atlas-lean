# ENSEMBLE COMPUTATION is NP-complete

The decision problem [ENSEMBLE COMPUTATION](ensemble-computation-dec.md) belongs to NP, and every decision problem in NP reduces to it by a polynomial-time many-one reduction.

Here NP-complete means: in NP and NP-hard, that is, every decision problem in NP reduces to it by a polynomial-time many-one reduction.

The proof has two independent parts: [ENSEMBLE COMPUTATION belongs to NP](ensemble-computation-mem-np.md), and [VERTEX COVER reduces to ENSEMBLE COMPUTATION](vertex-cover-dec-poly-many-one-red-ensem.md), a reduction in the direction from VERTEX COVER to this problem. Since VERTEX COVER is NP-complete and NP-hardness transfers along polynomial-time many-one reductions, the reduction gives NP-hardness.

## Depends on

- [Ensemble Computation Dec](ensemble-computation-dec.md)
- [NP-complete decision problems](../../../../complexity-classes/mahaney-s-theorem/npcomplete.md)

## Proof depends on

- [ENSEMBLE COMPUTATION belongs to NP](ensemble-computation-mem-np.md)
- [VERTEX COVER reduces to ENSEMBLE COMPUTATION](vertex-cover-dec-poly-many-one-red-ensem.md)
- [VERTEX-COVER (exact size $k$) is NP-complete](../../../graph-covering-and-domination/cliques-independent-sets-and-bicliques/clique-independent-set-and-vertex-cover/part-08/vertex-cover-dec-np-complete.md)
- [NP-hardness transfers along reductions](../../../satisfiability/boolean-satisfiability-optimization-and-non-tautology/3-satisfiability/np-hard-of-poly-many-one-red.md)

## Sources

- M. R. Garey and D. S. Johnson, *Computers and Intractability: A Guide to the Theory of NP-Completeness*, W. H. Freeman (1979), problem [PO9] ENSEMBLE COMPUTATION; the proof is Theorem 3.6 in Section 3.2.2 of the book (local replacement, a transformation from VERTEX COVER).
