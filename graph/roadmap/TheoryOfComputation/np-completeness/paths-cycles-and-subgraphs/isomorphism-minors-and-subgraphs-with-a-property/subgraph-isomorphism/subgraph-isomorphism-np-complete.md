# SUBGRAPH ISOMORPHISM is NP-complete

The decision problem SUBGRAPH ISOMORPHISM belongs
to NP, and every decision problem $L$ in NP has a polynomial-time many-one reduction to
SUBGRAPH ISOMORPHISM.

Here NP-complete means: in NP and NP-hard, that is, every decision problem in NP reduces to it by a polynomial-time many-one reduction.

The proof has two independent parts: [SUBGRAPH ISOMORPHISM belongs to NP](subgraph-isomorphism-mem-np.md), and [CLIQUE reduces to SUBGRAPH ISOMORPHISM](clique-dec-poly-many-one-red-subgraph-is.md), a reduction in the direction from CLIQUE to this problem. Since CLIQUE is NP-complete and NP-hardness transfers along polynomial-time many-one reductions, the reduction gives NP-hardness.

## Depends on

- [SUBGRAPH ISOMORPHISM as a decision problem](subgraph-isomorphism-dec.md)
- [NP-complete decision problems](../../../../complexity-classes/mahaney-s-theorem/npcomplete.md)

## Proof depends on

- [SUBGRAPH ISOMORPHISM belongs to NP](subgraph-isomorphism-mem-np.md)
- [CLIQUE reduces to SUBGRAPH ISOMORPHISM](clique-dec-poly-many-one-red-subgraph-is.md)
- [CLIQUE is NP-complete](../../../graph-covering-and-domination/cliques-independent-sets-and-bicliques/clique-independent-set-and-vertex-cover/part-08/clique-dec-np-complete.md)
- [NP-hardness transfers along reductions](../../../satisfiability/boolean-satisfiability-optimization-and-non-tautology/3-satisfiability/np-hard-of-poly-many-one-red.md)

## Sources

- Michael R. Garey and David S. Johnson, *Computers and Intractability* (1979), SUBGRAPH ISOMORPHISM.
