# SET COVER is NP-complete

The SET COVER decision problem lies in NP, and every decision
problem $L$ in NP has a polynomial-time many-one reduction to SET COVER.

Here NP-complete means: in NP and NP-hard, that is, every decision problem in NP reduces to it by a polynomial-time many-one reduction.

The proof has two independent parts: [SET COVER belongs to NP](set-cover-mem-np.md), and [VERTEX COVER reduces to SET COVER](vertex-cover-dec-poly-many-one-red-set-c.md), a reduction in the direction from VERTEX COVER to this problem. Since VERTEX COVER is NP-complete and NP-hardness transfers along polynomial-time many-one reductions, the reduction gives NP-hardness.

## Depends on

- [The SET COVER decision problem](set-cover-dec.md)
- [NP-complete decision problems](../../../../complexity-classes/mahaney-s-theorem/npcomplete.md)

## Proof depends on

- [SET COVER belongs to NP](set-cover-mem-np.md)
- [VERTEX COVER reduces to SET COVER](vertex-cover-dec-poly-many-one-red-set-c.md)
- [VERTEX-COVER (exact size $k$) is NP-complete](../../../graph-covering-and-domination/cliques-independent-sets-and-bicliques/clique-independent-set-and-vertex-cover/part-08/vertex-cover-dec-np-complete.md)
- [NP-hardness transfers along reductions](../../../satisfiability/boolean-satisfiability-optimization-and-non-tautology/3-satisfiability/np-hard-of-poly-many-one-red.md)

## Sources

- Michael R. Garey and David S. Johnson, *Computers and Intractability* (1979), SET COVER; Richard M. Karp, "Reducibility among combinatorial problems" (1972).
