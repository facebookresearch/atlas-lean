# CONNECTED DOMINATING SET ON SPLIT GRAPHS is NP-complete

The CONNECTED DOMINATING SET ON SPLIT GRAPHS decision problem lies in NP, and every decision problem in NP has a polynomial-time many-one reduction to it.

Instance: a split graph `G = (V, E)`, that is, a graph whose vertex set can be partitioned into a clique and an independent set, and a positive integer `K`. Question: is there a dominating set `V' ⊆ V` with `|V'| ≤ K` such that the induced subgraph `G[V']` is connected?

Here NP-complete means: in NP and NP-hard, that is, every decision problem in NP reduces to it by a polynomial-time many-one reduction.

The proof has two independent parts: [CONNECTED DOMINATING SET ON SPLIT GRAPHS belongs to NP](split-connected-dominating-set-mem-np.md), and [SAT reduces to CONNECTED DOMINATING SET ON SPLIT GRAPHS](sat-dec-poly-many-one-red-split-connecte.md), a reduction in the direction from SAT to this problem. Since SAT is NP-complete and NP-hardness transfers along polynomial-time many-one reductions, the reduction gives NP-hardness.

## Depends on

- [The CONNECTED DOMINATING SET ON SPLIT GRAPHS decision problem](split-connected-dominating-set-dec.md)
- [NP-complete decision problems](../../../../complexity-classes/mahaney-s-theorem/npcomplete.md)

## Proof depends on

- [CONNECTED DOMINATING SET ON SPLIT GRAPHS belongs to NP](split-connected-dominating-set-mem-np.md)
- [SAT reduces to CONNECTED DOMINATING SET ON SPLIT GRAPHS](sat-dec-poly-many-one-red-split-connecte.md)
- [Cook–Levin theorem](../../../cook-levin/polynomial-time-verifier-for-sat/part-08/cook-levin-sat-np-complete.md)
- [NP-hardness transfers along reductions](../../../satisfiability/boolean-satisfiability-optimization-and-non-tautology/3-satisfiability/np-hard-of-poly-many-one-red.md)

## Sources

- K. White, M. Farber and W. Pulleyblank, "Steiner trees, connected domination and strongly chordal graphs", Networks 15 (1985), 109-124, doi:10.1002/net.3230150109.
- A. Mohanapriya, P. Renjith and N. Sadagopan, "On convexity in split graphs: complexity of Steiner tree and domination", Journal of Combinatorial Optimization 47 (2024), no. 2, article 8, doi:10.1007/s10878-024-01105-1 (arXiv:2210.02288, Section 3, "Application 4: Domination and its variants").
