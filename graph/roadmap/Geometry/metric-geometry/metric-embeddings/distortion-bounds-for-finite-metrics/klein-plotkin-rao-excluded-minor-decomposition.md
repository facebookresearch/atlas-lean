# Klein–Plotkin–Rao decomposition of minor-free graphs

A graph with no K_{r,r} minor can be cut, at capacity cost proportional to r times its total capacity-weighted length divided by Delta, into pieces of weak diameter O(r^2 Delta); consequently its uniform multicommodity flow–cut gap is O(r^3).

**Theorem (Klein, Plotkin and Rao, 1993).** There are absolute constants $C_1, C_2, C_3$ such that the following holds. Let $r \ge 2$ be an integer and let $G = (V, E)$ be a finite connected graph with no minor isomorphic to $K_{r,r}$ (minors arise by deleting edges and vertices and contracting edges). Let $\ell : E \to [0, \infty)$ be edge lengths, $d_\ell$ the induced weighted shortest-path distance on $V$, $\mathrm{cap} : E \to [0, \infty)$ capacities, $W = \sum_{e \in E} \mathrm{cap}(e)\, \ell(e)$, and $\Delta > 0$. Then there is a set $F \subseteq E$ of edges whose total capacity satisfies

$$
\sum_{e \in F} \mathrm{cap}(e) \le C_1\, \frac{r\, W}{\Delta},
$$

such that every connected component $K$ of $(V, E \setminus F)$ has *weak diameter* at most $C_2 r^2 \Delta$: $d_\ell(u, v) \le C_2 r^2 \Delta$ for all $u, v \in K$, distances being measured in $G$. A polynomial-time algorithm, run on an arbitrary graph, outputs either such a set $F$ or a $K_{r,r}$ minor. Note that the left side is the capacity of the cut edges, not their capacity times length; the right side scales correctly, since multiplying all lengths and $\Delta$ by the same factor leaves it unchanged.

Consequently, for the uniform multicommodity flow problem on such a graph with $|V| \ge 2$ (one commodity with unit demand for every unordered pair of distinct vertices, edge capacities $\mathrm{cap}$), the maximum concurrent flow value $\lambda^*$ and the minimum ratio cut $\Phi^* = \min_{\emptyset \ne S \subsetneq V} \mathrm{cap}(E(S, V \setminus S)) / (|S|\, |V \setminus S|)$ satisfy $\lambda^* \le \Phi^* \le C_3 r^3 \lambda^*$.

## Expansion

*Chopping.* Perform $r$ rounds. In each round, in every current piece choose a root and compute weighted distances from it inside the piece; choose an offset $a \in [0, \Delta)$ and delete the edges whose endpoints have labels in different slabs $[a + j\Delta, a + (j + 1)\Delta)$, $j \in \mathbb{Z}$. An edge $e$ with labels differing by at most $\ell(e)$ is deleted for a set of offsets of measure at most $\min(\ell(e), \Delta)$, so for a uniformly random offset the expected deleted capacity in one round is at most $W/\Delta$, and some offset achieves at most the average; over $r$ rounds the deleted capacity is at most $rW/\Delta$. Zero-length edges are never deleted, and edges of zero capacity cost nothing.

*Weak diameter.* If after the $r$ rounds some component contained two vertices at $G$-distance more than $C_2 r^2 \Delta$, then from the nested slabs of the successive rounds and shortest paths joining far-apart vertices Klein, Plotkin and Rao extract $r$ disjoint connected branch sets on one side and $r$ on the other, pairwise adjacent, i.e. a $K_{r,r}$ minor. *Flow–cut gap.* By linear programming duality, $\lambda^* = \min_\ell W(\ell) / \sum_{\{u,v\}} d_\ell(u, v)$ over nonnegative lengths. Applying the decomposition to an optimal $\ell$ with $\Delta$ a suitable multiple of the average pairwise distance divided by $r^2$, a constant fraction of the pair distances is separated by $F$, and grouping components yields a set $S$ with ratio $O(r^3) \lambda^*$; the inequality $\lambda^* \le \Phi^*$ holds in every graph.

Key unstated prerequisites needed before this node is ready for formalization:

- Graph minors and the extraction of a $K_{r,r}$ minor from layered shortest-path decompositions
- Weighted shortest-path layering with random or averaged offsets, and the per-edge cutting probability
- Linear programming duality between maximum concurrent flow and minimum length-weighted metrics
- Rounding a decomposition into a ratio cut for uniform demands

## Depends on

- [Leighton–Rao multicommodity flow–cut gap theorem](../../../../GraphTheory/matchings-and-flows/t-joins-dijoins-and-network-flows/leighton-rao-multicommodity-flow-cut-gap.md)
- [Graph minor relation](../../../../GraphTheory/planar-graphs-and-minors/graph-minors/is-minor.md)

## Proof depends on

- [Leighton–Rao multicommodity flow–cut gap theorem](../../../../GraphTheory/matchings-and-flows/t-joins-dijoins-and-network-flows/leighton-rao-multicommodity-flow-cut-gap.md)
- [Graph minor relation](../../../../GraphTheory/planar-graphs-and-minors/graph-minors/is-minor.md)

## Sources

- P. Klein, S. A. Plotkin and S. Rao, "Excluded minors, network decomposition, and multicommodity flow", *Proceedings of the 25th ACM Symposium on Theory of Computing* (STOC 1993), 682–690, [https://doi.org/10.1145/167088.167261](https://doi.org/10.1145/167088.167261) (main decomposition lemma and the uniform-demand flow–cut theorem, stated in the abstract).
