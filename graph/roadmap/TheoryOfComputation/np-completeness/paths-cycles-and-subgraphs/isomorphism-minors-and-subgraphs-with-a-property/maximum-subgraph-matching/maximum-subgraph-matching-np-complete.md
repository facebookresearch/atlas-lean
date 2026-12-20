# MAXIMUM SUBGRAPH MATCHING is NP-complete

The decision problem MAXIMUM SUBGRAPH MATCHING is NP-complete: it belongs to NP, and every
decision problem in NP has a polynomial-time many-one reduction to it.

Source: Garey and Johnson (1979), [GT50].

Here NP-complete means: in NP and NP-hard, that is, every decision problem in NP reduces to it by a polynomial-time many-one reduction.

The proof has two independent parts: [MAXIMUM SUBGRAPH MATCHING belongs to NP](maximum-subgraph-matching-mem-np.md), and [CLIQUE reduces to MAXIMUM SUBGRAPH MATCHING](clique-dec-poly-many-one-red-maximum-sub.md), a reduction in the direction from CLIQUE to this problem. Since CLIQUE is NP-complete and NP-hardness transfers along polynomial-time many-one reductions, the reduction gives NP-hardness.

## Depends on

- [The decision problem MAXIMUM SUBGRAPH MATCHING](maximum-subgraph-matching-dec.md)
- [NP-complete decision problems](../../../../complexity-classes/mahaney-s-theorem/npcomplete.md)

## Proof depends on

- [MAXIMUM SUBGRAPH MATCHING belongs to NP](maximum-subgraph-matching-mem-np.md)
- [CLIQUE reduces to MAXIMUM SUBGRAPH MATCHING](clique-dec-poly-many-one-red-maximum-sub.md)
- [CLIQUE is NP-complete](../../../graph-covering-and-domination/cliques-independent-sets-and-bicliques/clique-independent-set-and-vertex-cover/part-08/clique-dec-np-complete.md)
- [NP-hardness transfers along reductions](../../../satisfiability/boolean-satisfiability-optimization-and-non-tautology/3-satisfiability/np-hard-of-poly-many-one-red.md)
