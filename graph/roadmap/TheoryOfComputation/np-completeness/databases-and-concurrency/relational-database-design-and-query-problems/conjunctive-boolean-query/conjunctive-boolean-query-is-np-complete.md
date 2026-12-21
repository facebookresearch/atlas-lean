# CONJUNCTIVE BOOLEAN QUERY is NP-complete

The decision problem [CONJUNCTIVE BOOLEAN QUERY](conjunctive-boolean-query-dec.md) belongs to NP, and every decision problem in NP reduces to it by a polynomial-time many-one reduction.

Here NP-complete means: in NP and NP-hard, that is, every decision problem in NP reduces to it by a polynomial-time many-one reduction.

The proof has two independent parts: [CONJUNCTIVE BOOLEAN QUERY belongs to NP](conjunctive-boolean-query-mem-np.md), and [CLIQUE reduces to CONJUNCTIVE BOOLEAN QUERY](clique-dec-poly-many-one-red-conjunctive.md), a reduction in the direction from CLIQUE to this problem. Since CLIQUE is NP-complete and NP-hardness transfers along polynomial-time many-one reductions, the reduction gives NP-hardness.

## Depends on

- [Conjunctive Boolean Query Dec](conjunctive-boolean-query-dec.md)
- [NP-complete decision problems](../../../../complexity-classes/mahaney-s-theorem/npcomplete.md)

## Proof depends on

- [CONJUNCTIVE BOOLEAN QUERY belongs to NP](conjunctive-boolean-query-mem-np.md)
- [CLIQUE reduces to CONJUNCTIVE BOOLEAN QUERY](clique-dec-poly-many-one-red-conjunctive.md)
- [CLIQUE is NP-complete](../../../graph-covering-and-domination/cliques-independent-sets-and-bicliques/clique-independent-set-and-vertex-cover/part-08/clique-dec-np-complete.md)
- [NP-hardness transfers along reductions](../../../satisfiability/boolean-satisfiability-optimization-and-non-tautology/3-satisfiability/np-hard-of-poly-many-one-red.md)

## Sources

- M. R. Garey and D. S. Johnson, *Computers and Intractability: A Guide to the Theory of NP-Completeness*, W. H. Freeman (1979), problem [SR31] CONJUNCTIVE BOOLEAN QUERY, p. 233 (reference [Chandra and Merlin, 1977]; transformation from CLIQUE).
- A. K. Chandra and P. M. Merlin, "Optimal implementation of conjunctive queries in relational data bases", Proceedings of the 9th Annual ACM Symposium on Theory of Computing (STOC 1977), 77-90, doi:10.1145/800105.803397.
