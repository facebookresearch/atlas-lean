# Encoding a polynomial by a quantum graph

Let $k\ge 6$ and $S=\{1-1/n:n=1,2,\ldots\}$. From any $p\in\mathbb Z[x_1,\ldots,x_k]$ one can effectively construct an unlabeled quantum graph $F_p$ with integer coefficients such that

$$
\bigl(\exists x\in S^k:\ p(x)<0\bigr)
\quad\Longleftrightarrow\quad
\bigl(\exists G:\ t(F_p;G)<0\bigr),
$$

where $G$ ranges over nonempty finite simple graphs. A quantum graph here is a finite formal sum $F_p=\sum_j a_j H_j$ of finite simple graphs, evaluated by $t(F_p;G)=\sum_j a_j t(H_j;G)$.

## Proof sketch

Form the penalty polynomial $q(x,y)$ and choose the explicit stringent graph $H$ on $k$ vertices from Lemma 4.2. Label its vertices $1,\ldots,k$. For a placement of the labels in $G$ that preserves both adjacency and nonadjacency, let $U_i$ be the subgraph induced by the possible images of label $i$ when all other labels stay fixed. Put $v_i=|V(U_i)|/|V(G)|$. This is positive: the original image of label $i$ is one possible choice.

To count a vertex, an edge or a triangle in $U_i$, adjoin an unlabeled clique of size one, two or three to $H$. Each new vertex must have the same adjacencies to labels other than $i$ as vertex $i$ does; adjacency to $i$ itself is unrestricted. Inclusion–exclusion expresses these conditions as integer linear combinations of labeled graphs. The three conditional densities are $v_i$, $e_i=v_i^2t(K_2;U_i)$, and $b_i=v_i^3t(K_3;U_i)$.

Substitute $e_i/v_i^2$ and $b_i/v_i^3$ for $x_i$ and $y_i$ in $q$, and multiply by $\prod_i v_i^{3\deg(q)}$ to clear the denominators. Products glue equally labeled vertices; forgetting the labels averages over their placements. The resulting quantum graph has integer coefficients.

If $p$ is nonnegative on the grid, Lemma 5.4 makes $q$ nonnegative throughout the edge–triangle region. Bollobás's bound puts every pair of densities of $U_i$ in that region. Thus each preserving placement contributes a nonnegative value by (5.6), and nonpreserving placements contribute zero. Conversely, at a negative grid point $x_i=1-1/n_i$, replace vertex $i$ of $H$ by a clique of size $n_i$, joining cliques exactly along edges of $H$. Stringency forces each preserving placement to select one vertex from each prescribed clique; then $U_i=K_{n_i}$. Its edge and triangle densities are $x_i$ and $2x_i^2-x_i$, so the penalty vanishes. Such placements exist and contribute strictly negative values, making the unlabeled density negative. The zero polynomial can be encoded by the zero quantum graph.

## Depends on

- [Finite simple graph](../../../planar-graphs-and-minors/graph-minors-and-width-parameters/graph-minors/fin-graph.md)
- [Homomorphism density](../../../random-graphs/graph-limits/hom-density.md)

## Proof depends on

- [A penalty polynomial for the edge–triangle region](edge-triangle-penalty-polynomial.md)
- [Bollobás's piecewise-linear bound for triangle density](bollobas-triangle-density-bound.md)

## Sources

- H. Hatami and S. Norine, “Undecidability of linear inequalities in graph homomorphism densities”, *J. Amer. Math. Soc.* 24 (2011), 547–565, [doi:10.1090/S0894-0347-2010-00687-X](https://doi.org/10.1090/S0894-0347-2010-00687-X). [arXiv:1005.2382v3](https://arxiv.org/abs/1005.2382v3), §2, pp. 3–4 (multiplication and unlabeling); §3, (3.2) (inclusion–exclusion); Lemma 4.2; §5, pp. 12–15: Lemma 5.4, (5.6), Claims 5.7–5.8 and the proof of Theorem 2.12.
