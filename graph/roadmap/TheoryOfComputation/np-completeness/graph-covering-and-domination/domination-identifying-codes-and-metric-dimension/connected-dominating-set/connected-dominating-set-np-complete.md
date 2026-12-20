# CONNECTED DOMINATING SET is NP-complete

The decision problem CONNECTED DOMINATING SET
belongs to NP, and every decision problem in NP reduces to it by a polynomial-time many-one
reduction.

Here NP-complete means: in NP and NP-hard, that is, every decision problem in NP reduces to it by a polynomial-time many-one reduction.

The proof has two independent parts: [CONNECTED DOMINATING SET belongs to NP](connected-dominating-set-mem-np.md), and [VERTEX COVER reduces to CONNECTED DOMINATING SET](vertex-cover-dec-poly-many-one-red-conne.md), a reduction in the direction from VERTEX COVER to this problem. Since VERTEX COVER is NP-complete and NP-hardness transfers along polynomial-time many-one reductions, the reduction gives NP-hardness.

## Depends on

- [The decision problem CONNECTED DOMINATING SET](connected-dominating-set-dec.md)
- [NP-complete decision problems](../../../../complexity-classes/mahaney-s-theorem/npcomplete.md)

## Proof depends on

- [CONNECTED DOMINATING SET belongs to NP](connected-dominating-set-mem-np.md)
- [VERTEX COVER reduces to CONNECTED DOMINATING SET](vertex-cover-dec-poly-many-one-red-conne.md)
- [VERTEX-COVER (exact size $k$) is NP-complete](../../cliques-independent-sets-and-bicliques/clique-independent-set-and-vertex-cover/part-08/vertex-cover-dec-np-complete.md)
- [NP-hardness transfers along reductions](../../../satisfiability/boolean-satisfiability-optimization-and-non-tautology/3-satisfiability/np-hard-of-poly-many-one-red.md)

## Sources

- Michael R. Garey and David S. Johnson, *Computers and Intractability* (1979), CONNECTED DOMINATING SET.
