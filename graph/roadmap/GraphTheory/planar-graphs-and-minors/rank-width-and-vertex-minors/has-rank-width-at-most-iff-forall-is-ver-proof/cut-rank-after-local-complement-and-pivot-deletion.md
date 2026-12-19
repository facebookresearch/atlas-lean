# Cut-rank after a local complementation or a pivot, and a deletion

Let $G$ be a finite simple graph with vertex set $V$ and adjacency matrix $M$ over the two-element
field $\mathrm{GF}(2)$, and for $X, Y \subseteq V$ let $M[X, Y]$ be the submatrix with rows $X$ and
columns $Y$. Let $v \in V$, let $Y_1 \subseteq V \setminus \{v\}$ and put
$Y_2 = V \setminus Y_1 \setminus \{v\}$. Write $G * v \setminus v$ for the graph obtained by
[local complementation](../local-complement.md) at $v$ followed by deleting $v$, and $\rho$ for the
[cut-rank function](../cut-rank.md). Then, with ranks over $\mathrm{GF}(2)$,

$$\rho_{G * v \setminus v}(Y_1) = \operatorname{rk} \begin{pmatrix} 1 & M[\{v\}, Y_2] \\ M[Y_1, \{v\}] & M[Y_1, Y_2] \end{pmatrix} - 1.$$

If moreover $w$ is a neighbour of $v$, and $G \wedge vw \setminus v$ is the graph obtained by
[pivoting](../pivot.md) the edge $vw$ and then deleting $v$, then

$$\rho_{G \wedge vw \setminus v}(Y_1) = \operatorname{rk} \begin{pmatrix} 0 & M[\{v\}, Y_2] \\ M[Y_1, \{v\}] & M[Y_1, Y_2] \end{pmatrix} - 1.$$

The source proves both identities by elementary row operations: it splits the rows and columns of
the adjacency matrix of $G * v$ (respectively $G \wedge vw$) on $Y_1 \times Y_2$ according to
adjacency to $v$ (and to $w$), and adds a row for $v$.

## Remarks

- The source writes the hypothesis as $Y_1 \subseteq V$ (Proposition 4.3, p. 14); both sides of
  the identities are cut-ranks in graphs without the vertex $v$, which this page records as
  $Y_1 \subseteq V \setminus \{v\}$.

## Depends on

- [Cut-rank function](../cut-rank.md)
- [Local complementation](../local-complement.md)
- [Pivoting an edge](../pivot.md)

## Sources

- S. Oum, *Rank-width and vertex-minors*, J. Combin. Theory Ser. B 95 (2005) 79–100; read in the author's revised preprint of 18 April 2005 (https://sangil.dimag.kr/pdf/vertexminor-revision.pdf), whose numbering is cited here, Proposition 4.3, pp. 14–16, with its proof; not confirmed against the published text.
