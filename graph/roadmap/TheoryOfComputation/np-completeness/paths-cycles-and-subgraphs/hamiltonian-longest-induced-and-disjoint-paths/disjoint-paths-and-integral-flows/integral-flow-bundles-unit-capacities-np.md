# INTEGRAL FLOW WITH BUNDLES OF UNIT CAPACITY is NP-complete

The decision problem INTEGRAL FLOW WITH BUNDLES OF UNIT CAPACITY belongs to NP, and every decision problem in NP has a polynomial-time many-one reduction to it.

Here NP-complete means: in NP and NP-hard, that is, every decision problem in NP reduces to it by a polynomial-time many-one reduction.

The proof has two independent parts: [INTEGRAL FLOW WITH BUNDLES with unit capacities and two-arc bundles belongs to NP](integral-flow-bundles-unit-capacities-me.md), and [INDEPENDENT SET reduces to INTEGRAL FLOW WITH BUNDLES with unit capacities and two-arc bundles](ind-set-dec-poly-many-one-red-integral-f.md), a reduction in the direction from INDEPENDENT SET to this problem. Since INDEPENDENT SET is NP-complete and NP-hardness transfers along polynomial-time many-one reductions, the reduction gives NP-hardness.

## Depends on

- [INTEGRAL FLOW WITH BUNDLES OF UNIT CAPACITY as a decision problem](integral-flow-bundles-unit-capacities-de.md)
- [NP-complete decision problems](../../../../complexity-classes/mahaney-s-theorem/npcomplete.md)

## Proof depends on

- [INTEGRAL FLOW WITH BUNDLES with unit capacities and two-arc bundles belongs to NP](integral-flow-bundles-unit-capacities-me.md)
- [INDEPENDENT SET reduces to INTEGRAL FLOW WITH BUNDLES with unit capacities and two-arc bundles](ind-set-dec-poly-many-one-red-integral-f.md)
- [INDEPENDENT-SET is NP-complete](../../../graph-covering-and-domination/cliques-independent-sets-and-bicliques/clique-independent-set-and-vertex-cover/part-08/ind-set-dec-np-complete.md)
- [NP-hardness transfers along reductions](../../../satisfiability/boolean-satisfiability-optimization-and-non-tautology/3-satisfiability/np-hard-of-poly-many-one-red.md)

## Sources

- M. R. Garey and D. S. Johnson, *Computers and Intractability: A Guide to the Theory of NP-Completeness*, W. H. Freeman (1979), problem [ND36] INTEGRAL FLOW WITH BUNDLES, p. 216, comment ("Remains NP-complete if all capacities are 1 and all bundles have two arcs").
- S. Sahni, "Computationally related problems", SIAM Journal on Computing 3 (1974), 262-279, doi:10.1137/0203021 (Problem N(iv), Theorem 2.2).
