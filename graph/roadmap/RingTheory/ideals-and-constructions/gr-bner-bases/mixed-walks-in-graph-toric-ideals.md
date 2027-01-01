# Mixed walks and reduced Gröbner bases of graph toric ideals

Let $G=(V,E)$ be a finite simple connected graph, and let $K$ be any field. Its toric ideal $I_G$ is the kernel of the map $K[x_e:e\in E]\to K[t_v:v\in V]$ sending $x_{\{u,v\}}$ to $t_ut_v$. Let $w=(e_1,\ldots,e_{2q})$ be an even closed walk: it takes $2q$ successive edge steps in $G$ and returns to its starting vertex. Define its two edge products and their binomial by

$$
M_+(w)=\prod_{j=1}^q x_{e_{2j-1}},\qquad M_-(w)=\prod_{j=1}^q x_{e_{2j}},\qquad B_w=M_+(w)-M_-(w).
$$

Positions refer to edge *occurrences*: traversing an edge twice uses its variable twice. Assume $w$ is **primitive**: $B_w$ is nonzero and no shorter even closed walk of positive length has its odd and even products dividing $M_+(w)$ and $M_-(w)$, respectively. For a primitive walk the odd-position and even-position edges form disjoint classes.

Let $H_w$ consist of the vertices and edges actually traversed by $w$. A block is a maximal connected subgraph of $H_w$ having no cut vertex of its own (a vertex whose deletion increases the number of connected components). A cyclic block is one that is a cycle. Call a cyclic block **pure** if all its edges are odd-position edges or all are even-position edges; call $w$ **mixed** if it has no pure cyclic block.

Then $B_w$, up to sign, occurs in the reduced Gröbner basis of $I_G$ for **some** monomial order if and only if $w$ is mixed. Thus each cyclic block must contain edges of both parities; the test does not apply to cut edges. The universal Gröbner basis here is the union of the reduced bases over all monomial orders, not their intersection.

## Depends on

- [Field](../../../Algebra/rings-and-fields/field.md), for the coefficient field $K$.
- [Finite simple graph](../../../GraphTheory/planar-graphs-and-minors/graph-minors/fin-graph.md), for the undirected loopless ambient graph.
- [A cut edge is an edge whose deletion increases the number of connected components](../../../GraphTheory/paths-cycles-connectivity/connectivity-cuts-and-menger/bridges-and-bridgeless-graphs/is-bridge-iff-nat-card-connected-compone.md), applied to the traversed subgraph $H_w$, not to all of $G$.
- [Vertex set of a block](../../../GraphTheory/paths-cycles-connectivity/trees/block-graph/is-block-set.md) and [Cut vertex](../../../GraphTheory/paths-cycles-connectivity/trees/block-graph/is-cut-vertex.md), applied to the traversed subgraph $H_w$; a block of $H_w$ is the subgraph induced on such a vertex set.
- [Monomial map of a toric model](../toric-ideals-and-markov-bases/toric-map.md) and [Toric ideal](../toric-ideals-and-markov-bases/toric-ideal.md), with one variable per edge and exponent one at each of its two endpoints.
- [Cycles in a graph](../../../GraphTheory/paths-cycles-connectivity/cycles-cycle-lengths-and-cycle-covers/cycle-covers/cycle.md), for the cycle subgraphs tested inside $H_w$. The walk itself may repeat vertices and edges.
- [Monomial order](monomial-order.md) and [Gröbner basis](is-groebner-basis.md). In a reduced basis each member is monic, and none of its monomials is divisible by another member's leading monomial.

## Proof depends on

- [A binomial lies in the toric ideal iff its exponents have the same statistic](../toric-ideals-and-markov-bases/monomial-sub-monomial-mem-toric-ideal-if.md), applied to the two edge products of an even closed walk (Tatakis–Thoma, arXiv v1, §2, p. 2).
- The block structure of primitive walks, due to Reyes, Tatakis and Thoma as recalled in Theorem 2.2 (v1, p. 3), distinguishes cyclic blocks from cut edges and specifies which edges can be repeated.
- Tatakis–Thoma, Proposition 3.2 (v1, pp. 5–6), exclude a pure cyclic block. For the converse the proof of Theorem 3.4 (v1, pp. 6–8) uses an elimination order for the edges outside $H_w$ and weights indexed by the cyclic blocks inside it.

## Expansion

Formalize Theorem 3.4 for the edge monomial map, retaining the primitivity hypothesis. Use the block weights in the mixed case to exhibit one order for which the binomial occurs.

## Related results

- [Reduced Gröbner bases of binomial ideals and normal forms of terms](https://github.com/facebookresearch/atlas-lean/blob/eb6406ca45e71a05f26ba582984f9460bba22096/graph/roadmap/RingTheory/ideals-and-constructions/gr-bner-bases/monomials-modulo-a-binomial-ideal/reducing-a-single-term.md) concerns the form of the elements of a reduced basis, rather than which primitive walk binomials occur.

## Sources

- Christos Tatakis and Apostolos Thoma, [*On the universal Gröbner bases of toric ideals of graphs*](https://doi.org/10.1016/j.jcta.2011.01.005), *Journal of Combinatorial Theory, Series A* **118** (2011), no. 5, 1540–1548. Locators refer to [arXiv:1005.4278v1](https://arxiv.org/pdf/1005.4278v1): pp. 1–3 for the universal basis, edge binomial and walk conventions; Definitions 3.1 and 3.3, pp. 5–6, for pure blocks and mixed walks; Theorem 3.4, p. 6, and its proof through p. 8.
