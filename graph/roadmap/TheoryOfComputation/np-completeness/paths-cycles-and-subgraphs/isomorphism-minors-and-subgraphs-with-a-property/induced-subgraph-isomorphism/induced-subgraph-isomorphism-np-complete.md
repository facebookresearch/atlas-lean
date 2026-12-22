# INDUCED SUBGRAPH ISOMORPHISM is NP-complete

The decision problem INDUCED SUBGRAPH
ISOMORPHISM is in NP, and every decision problem in NP reduces to it by a polynomial-time
many-one reduction.

Here NP-complete means: in NP and NP-hard, that is, every decision problem in NP reduces to it by a polynomial-time many-one reduction.

The proof has two independent parts: [INDUCED SUBGRAPH ISOMORPHISM belongs to NP](induced-subgraph-isomorphism-mem-np.md), and [CLIQUE reduces to INDUCED SUBGRAPH ISOMORPHISM](clique-dec-poly-many-one-red-induced-sub.md), a reduction in the direction from CLIQUE to this problem. Since CLIQUE is NP-complete and NP-hardness transfers along polynomial-time many-one reductions, the reduction gives NP-hardness.

## Depends on

- [INDUCED SUBGRAPH ISOMORPHISM as a decision problem](induced-subgraph-isomorphism-dec.md)
- [NP-complete decision problems](../../../../complexity-classes/mahaney-s-theorem/npcomplete.md)

## Proof depends on

- [INDUCED SUBGRAPH ISOMORPHISM belongs to NP](induced-subgraph-isomorphism-mem-np.md)
- [CLIQUE reduces to INDUCED SUBGRAPH ISOMORPHISM](clique-dec-poly-many-one-red-induced-sub.md)
- [CLIQUE is NP-complete](../../../graph-covering-and-domination/cliques-independent-sets-and-bicliques/clique-independent-set-and-vertex-cover/part-08/clique-dec-np-complete.md)
- [NP-hardness transfers along reductions](../../../satisfiability/boolean-satisfiability-optimization-and-non-tautology/3-satisfiability/np-hard-of-poly-many-one-red.md)

## Sources

- Michael R. Garey and David S. Johnson, *Computers and Intractability* (1979), INDUCED SUBGRAPH ISOMORPHISM.
