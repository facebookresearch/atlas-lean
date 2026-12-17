# Kirchhoff's edge-inclusion formula on a finite multigraph

Let $G$ be a finite connected undirected multigraph with positive conductances $c(e)$, and draw $T_G$ from its [weighted spanning-tree law](weighted-spanning-tree-law.md). For a specified nonloop edge $e$ with endpoints $u\ne v$, let $R_{\rm eff}^G(u,v)$ be the effective resistance in the whole network between its endpoints. Then

$$
\mathbb P(e\in T_G)=c(e)R_{\rm eff}^G(u,v).
$$

The event refers to that particular edge, not to the union of the events for all parallel edges. All parallel edges contribute to the resistance, and the formula uses the conductance of the selected edge only.

## Expansion

Isolate the transfer-current identity for the inclusion probability of an individually identified edge in a weighted network with parallel edges.

- Prove that the unit current $i$ from $u$ to $v$ in $G$ satisfies $i(e)=c(e)R_{\rm eff}^G(u,v)$ (Lyons and Peres, 2020, §4.2, p. 105).

## Depends on

- [Weighted spanning-tree law on a finite network](weighted-spanning-tree-law.md)
- [Effective resistance on a finite multigraph](../../../GraphTheory/algebraic-graph-theory/part-01/effective-resistance-and-electrical-networks/effective-resistance.md)

## Proof depends on

- [Current of a potential](../../../GraphTheory/algebraic-graph-theory/part-01/effective-resistance-and-electrical-networks/current-of.md)
- [Thomson's principle, equality case](../../../GraphTheory/algebraic-graph-theory/part-01/effective-resistance-and-electrical-networks/flow-energy-eq-effective-resistance-iff.md)
- [Edge-inclusion probability equals the unit current through the edge](edge-inclusion-probability-equals-unit-current.md)
- [Effective resistance is a potential difference](../../../GraphTheory/algebraic-graph-theory/part-01/effective-resistance-and-electrical-networks/effective-resistance-eq-sub-of-laplacian.md)

## Remarks

The [simple-graph form](../../../GraphTheory/algebraic-graph-theory/part-01/effective-resistance-and-electrical-networks/kirchhoff-effective-resistance-formula-weighted.md) indexes an edge by its endpoints only.

## Sources

- I. Benjamini, R. Lyons, Y. Peres and O. Schramm, *Uniform spanning forests*, Ann. Probab. 29 (2001), 1–65, [DOI](https://doi.org/10.1214/aop/1008956321), §2, pp. 5–6 for multigraphs and edge identities, and §4, Theorem 4.1, Eq. (4.6), and the proof of Rayleigh's monotonicity principle immediately before Corollary 4.3, pp. 9–12, for the probability of a specified edge and the current–energy relation.
- R. Lyons and Y. Peres, [*Probability on Trees and Networks*](https://rdlyons.pages.iu.edu/prbtree/book_corr.pdf), Cambridge University Press, 2016, §4.1 for weighted sampling with parallel copies and §4.2, p. 105, “Kirchhoff's Effective Resistance Formula” for the probability identity.
- R. Lyons and Y. Peres, *Probability on Trees and Networks*, version of 8 November 2020, read; published by Cambridge University Press, 2016.
