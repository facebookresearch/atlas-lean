# After deleting a vertex, or pivoting and deleting it, $(m, 2f)$-connectivity survives

Let $\mathbb{Z}_+$ be the set of nonnegative integers, let $m$ be an integer and let
$f \colon \mathbb{Z}_+ \to \mathbb{Z}_+$ be a nondecreasing function. Let $G$ be an
[$(m, f)$-connected](is-mg-connected.md) finite simple graph, let $v$ be a vertex of $G$ and let
$vw$ be an edge of $G$. Then the graph $G \setminus v$ obtained by deleting $v$, or the graph
$G \wedge vw \setminus v$ obtained by [pivoting](../pivot.md) the edge $vw$ and then deleting $v$,
is $(m, 2f)$-connected, where $2f$ is the function $\ell \mapsto 2 f(\ell)$.

The source's proof argues by contradiction: two partitions witnessing that neither graph is
$(m, 2f)$-connected are combined by the
[cut-rank inequality for deleting a vertex](cut-rank-deletion-inequality.md), and the size bounds
coming from the $(m, f)$-connectivity of $G$ then give a contradiction. Before combining them it
may replace $G$ by $G \wedge vw$: this keeps $(m, f)$-connectivity, as
[local complementation preserves the cut-rank function](../cut-rank-local-complement.md)
(Proposition 2.6, p. 8), and exchanges the two graphs, as pivoting $vw$ twice gives back $G$ since
[local complementation is an involution](../local-complement-local-complement.md).

## Depends on

- [$(m, g)$-connected graphs](is-mg-connected.md)
- [Pivoting an edge](../pivot.md)

## Proof depends on

- [A cut-rank inequality for deleting a vertex](cut-rank-deletion-inequality.md)
- [Local complementation preserves the cut-rank function](../cut-rank-local-complement.md)
- [Local complementation is an involution](../local-complement-local-complement.md)

## Sources

- S. Oum, *Rank-width and vertex-minors*, J. Combin. Theory Ser. B 95 (2005) 79–100; read in the author's revised preprint of 18 April 2005 (https://sangil.dimag.kr/pdf/vertexminor-revision.pdf), whose numbering is cited here, Lemma 5.2, p. 19, with its proof, pp. 19–20; not confirmed against the published text.
