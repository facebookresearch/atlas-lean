# EMBEDDING DIMENSION is NP-complete

The decision problem EMBEDDING DIMENSION belongs to NP, and every decision problem in NP has a polynomial-time many-one reduction to it.

Here NP-complete means: in NP and NP-hard, that is, every decision problem in NP reduces to it by a polynomial-time many-one reduction.

The proof has two independent parts: [EMBEDDING DIMENSION belongs to NP](embedding-dimension-mem-np.md), and [VERTEX COVER reduces to EMBEDDING DIMENSION](vertex-cover-dec-poly-many-one-red-embed.md), a reduction in the direction from VERTEX COVER to this problem. Since VERTEX COVER is NP-complete and NP-hardness transfers along polynomial-time many-one reductions, the reduction gives NP-hardness.

## Depends on

- [EMBEDDING DIMENSION as a decision problem](embedding-dimension-dec.md)
- [NP-complete decision problems](../../../../complexity-classes/mahaney-s-theorem/npcomplete.md)

## Proof depends on

- [EMBEDDING DIMENSION belongs to NP](embedding-dimension-mem-np.md)
- [VERTEX COVER reduces to EMBEDDING DIMENSION](vertex-cover-dec-poly-many-one-red-embed.md)
- [VERTEX-COVER (exact size $k$) is NP-complete](../../../graph-covering-and-domination/cliques-independent-sets-and-bicliques/clique-independent-set-and-vertex-cover/part-08/vertex-cover-dec-np-complete.md)
- [NP-hardness transfers along reductions](../../../satisfiability/boolean-satisfiability-optimization-and-non-tautology/3-satisfiability/np-hard-of-poly-many-one-red.md)

## Sources

- D. S. Johnson, "The NP-completeness column: an ongoing guide", Journal of Algorithms 3 (1982), 89-99, doi:10.1016/0196-6774(82)90011-6, problem [4] EMBEDDING DIMENSION (reference: Dewdney.
- transformation from VERTEX COVER).
- A. K. Dewdney, "The embedding dimension of a graph", Report No. 52, Department of Computer Science, University of Western Ontario, London, Ontario (1979), as cited by the column (Dewdney's report was not available; the column records the result and its attribution).
