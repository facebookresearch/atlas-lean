# A cut-rank inequality for deleting a vertex

Let $G$ be a finite simple graph, let $v$ be a vertex of $G$, and let $(X_1, X_2)$ and
$(Y_1, Y_2)$ be partitions of $V(G) \setminus \{v\}$. Write $\rho$ for the
[cut-rank function](../cut-rank.md), $G \setminus v$ for the graph obtained by deleting $v$, and
$G * v \setminus v$ for the graph obtained by [local complementation](../local-complement.md) at $v$
followed by deleting $v$. Then

$$\rho_{G \setminus v}(X_1) + \rho_{G * v \setminus v}(Y_1) \ge \rho_G(X_1 \cap Y_1) + \rho_G(X_2 \cap Y_2) - 1.$$

If $w$ is a neighbour of $v$ and $G \wedge vw \setminus v$ is the graph obtained by
[pivoting](../pivot.md) the edge $vw$ and then deleting $v$, then likewise

$$\rho_{G \setminus v}(X_1) + \rho_{G \wedge vw \setminus v}(Y_1) \ge \rho_G(X_1 \cap Y_1) + \rho_G(X_2 \cap Y_2) - 1.$$

The source's proof writes $\rho_{G \setminus v}(X_1)$ as the rank of a submatrix of the adjacency
matrix of $G$ and the second term on the left through
[the cut-rank formula after a local complementation or a pivot](cut-rank-after-local-complement-and-pivot-deletion.md),
and then applies the [submodularity of the ranks of submatrices](../submatrix-rank-submodular.md).

## Depends on

- [Cut-rank function](../cut-rank.md)
- [Local complementation](../local-complement.md)
- [Pivoting an edge](../pivot.md)

## Proof depends on

- [Cut-rank after a local complementation or a pivot, and a deletion](cut-rank-after-local-complement-and-pivot-deletion.md)
- [Submodularity of the ranks of submatrices](../submatrix-rank-submodular.md)

## Sources

- S. Oum, *Rank-width and vertex-minors*, J. Combin. Theory Ser. B 95 (2005) 79–100; read in the author's revised preprint of 18 April 2005 (https://sangil.dimag.kr/pdf/vertexminor-revision.pdf), whose numbering is cited here, Lemma 4.4, pp. 16–17, with its proof; not confirmed against the published text.
