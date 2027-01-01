# Polynomial-time decision for independent sets of fixed size

Fix a positive integer $t$. Given a finite simple graph $X$ on $n$ vertices in the [INDEPENDENT-SET encoding](../../../../TheoryOfComputation/np-completeness/graph-covering-and-domination/cliques-independent-sets-and-bicliques/clique-independent-set-and-vertex-cover/part-01/ind-set-dec.md) with target size $t$, one can decide in time polynomial in $n$ whether $X$ has an independent set of size $t$, that is, $t$ distinct pairwise nonadjacent vertices. The polynomial may depend on $t$. If $n<t$, the answer is no.

## Depends on

- [Finite simple graph](../../../../GraphTheory/planar-graphs-and-minors/graph-minors/fin-graph.md)
- [INDEPENDENT-SET](../../../../TheoryOfComputation/np-completeness/graph-covering-and-domination/cliques-independent-sets-and-bicliques/clique-independent-set-and-vertex-cover/part-01/ind-set-dec.md)
- [The complexity class P](../../../../TheoryOfComputation/complexity-classes/the-classes-p-np-and-conp/p.md)

## Proof depends on

- [Number of fixed-cardinality subsets](../../../../SetTheory/finite-sets/card-powerset-card.md)
- [Independent sets of the graph given by pair bits](../../../../TheoryOfComputation/np-completeness/graph-covering-and-domination/cliques-independent-sets-and-bicliques/clique-independent-set-and-vertex-cover/part-03/indep-iff.md)

## Sources

- L. Mančinska, P. Spaas, T. Spirig and M. Vernooij, [*Gap-preserving reductions and RE-completeness of independent set games*][mancinska2025independentset], FOCS 2025, pp. 1074–1090, read as arXiv:2505.05253v2, §1, p. 5, comparison with the classical problem after Corollary B.

[mancinska2025independentset]: https://doi.org/10.1109/FOCS63196.2025.00056
