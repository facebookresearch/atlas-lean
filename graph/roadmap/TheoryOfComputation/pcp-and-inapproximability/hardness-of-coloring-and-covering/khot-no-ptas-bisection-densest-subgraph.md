# Khot: no PTAS for min-bisection, densest subgraph and bipartite clique

Khot ruled out polynomial-time approximation schemes for graph min-bisection, densest k-subgraph and bipartite clique under a mild subexponential-time assumption, via a quasi-random PCP.

**Theorem (Khot, 2006).** If $\mathrm{NP} \not\subseteq \bigcap_{\varepsilon > 0} \mathrm{BPTIME}(2^{n^{\varepsilon}})$, then none of the following problems has a polynomial-time approximation scheme: minimum bisection of a graph, densest $k$-subgraph, and maximum bipartite clique (balanced biclique).

## Expansion

The reduction is from the minimum distance of a linear code, which is $\mathrm{NP}$-hard to approximate. Khot builds a PCP whose verifier's query pattern is quasi-random: the pairs of queried locations form a graph in which every set of a given density spans close to the expected number of edges. The main technical tool certifies that a given polynomial lies in a prescribed linear subspace of polynomials, by a certificate that is itself a polynomial checkable with a constant number of queries. Quasi-randomness then converts the PCP into gap instances of the three problems.

Key unstated prerequisites needed before this node is ready for formalization:

- Hardness of approximating the minimum distance of linear codes.
- Quasi-random graphs and the density of edges spanned by subsets.

## Depends on

- [The PCP theorem: NP = PCP(O(log n), O(1))](../pcp-theorem.md)

## Proof depends on

- [The PCP theorem: NP = PCP(O(log n), O(1))](../pcp-theorem.md)

## Sources

- S. Khot, "Ruling out PTAS for graph min-bisection, dense k-subgraph, and bipartite clique", SIAM Journal on Computing 36(4) (2006), 1025–1071, [doi:10.1137/S0097539705447037](https://doi.org/10.1137/S0097539705447037) (main theorem, stated in the abstract and Section 1).
