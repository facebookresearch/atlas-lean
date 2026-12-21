# Temperley's bijection between planar dimer coverings and spanning trees

On the Temperleyan superposition graph of a finite connected planar graph $G$ with a marked boundary root, dimer configurations are in explicit weight-preserving bijection with pairs of dual spanning trees of $G$ and $G^*$.

Let $G = (V, E)$ be a finite connected planar embedded graph with positive edge weights $\mathrm{wt} : E \to (0, \infty)$ and planar dual $G^* = (V^*, E^*)$. Form the bipartite **superposition (double) graph** $H_0$ whose white vertices are $V \sqcup V^*$ and whose black vertices are the edge midpoints $E_{\mathrm{mid}}$ (each midpoint $m_e$ joined to the two endpoints of $e$ in $G$ and the two endpoints of $e^*$ in $G^*$, inheriting weights $\mathrm{wt}(e)$ on primal half-edges and $1$ on dual half-edges). Fix a boundary vertex $r \in V$ incident to the outer face $r^* \in V^*$, and let $H := H_0 \setminus \{r, r^*\}$ be the resulting **Temperleyan graph**.

Then there is an explicit bijection between the set of spanning trees $T$ of $G$ (rooted at $r$) and the set $\mathcal{M}(H)$ of dimer configurations of $H$: orienting every edge of $T$ toward $r$ and every edge of the dual spanning tree $T^* := \{e^* : e \notin T\}$ toward $r^*$ pairs each vertex $v \in V \setminus \{r\}$ (respectively $u \in V^* \setminus \{r^*\}$) with the midpoint of its unique outgoing edge in $T$ (respectively $T^*$). Under this bijection, the weight of a dimer configuration equals the product of edge weights of the corresponding spanning tree $T$, so that $Z(H, \mathrm{wt})$ equals the weighted spanning-tree count given by Kirchhoff's matrix-tree theorem.

## Depends on

- [Dimer configuration and partition function on a finite weighted graph](dimer-configuration-and-partition-function.md)
- [Spanning tree](../../../GraphTheory/algebraic-graph-theory/spanning-trees-electrical-networks-and-sandpiles/kirchhoff-s-matrix-tree-theorem/is-spanning-tree.md)

## Proof depends on

- [Dimer configuration and partition function on a finite weighted graph](dimer-configuration-and-partition-function.md)
- [Kirchhoff's matrix-tree theorem](../../../GraphTheory/algebraic-graph-theory/spanning-trees-electrical-networks-and-sandpiles/kirchhoff-s-matrix-tree-theorem/kirchhoff-matrix-tree.md)

## Sources

- H. N. V. Temperley, *Enumeration of graphs on a large periodic lattice*, in *Combinatorics*, London Math. Soc. Lecture Note Ser. 13, Cambridge Univ. Press (1974), 202–204.
- R. W. Kenyon, J. G. Propp, and D. B. Wilson, *Trees and matchings*, Electron. J. Combin. 7 (2000), #R25, [EJC](https://doi.org/10.37236/1503), Theorem 1.
