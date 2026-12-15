# Minimal graphs of rank-width greater than $k$ for pivot-minors are $(k + 1, g)$-connected

Let $k \ge 1$, and let $g(n) = (6^n - 1)/5$ for nonnegative integers $n$. If a finite simple graph
$G$ does not have [rank-width at most](../has-rank-width-at-most.md) $k$, but every
[proper pivot-minor](../is-pivot-minor.md) of $G$ has rank-width at most $k$, then $G$ is
[$(k + 1, g)$-connected](is-mg-connected.md).

The source's proof first notes that $G$ is connected, since the rank-width of a disconnected graph
is the largest rank-width of its components, so that $G$ is $(1, g)$-connected. Assuming that $G$ is
$(m, g)$-connected but not $(m + 1, g)$-connected for some $m \le k$, it takes a partition $(A, B)$
of cut-rank $m$ with both sides larger than $g(m)$, a vertex $v \in A$ and a neighbour $w$; by
[the deletion lemma for connectivity](mg-connected-after-deletion-or-pivot.md) one of
$G \setminus v$ and $G \wedge vw \setminus v$, both proper pivot-minors, is $(m, 2g)$-connected,
[the branching lemma](k-branched-of-no-lowering-partition.md) then makes $B$ $k$-branched in that
graph, and the [submodularity of the ranks of submatrices](../submatrix-rank-submodular.md) yields a
contradiction with its connectivity. To take $G \setminus v$ as that graph, the source swaps $G$ and
$G \wedge vw$, which changes neither the cut-ranks
([local complementation preserves the cut-rank function](../cut-rank-local-complement.md),
Proposition 2.6, p. 8) nor the rank-width
([locally equivalent graphs have the same rank-width](../has-rank-width-at-most-iff.md),
Corollary 2.7, p. 8). The source applies the branching lemma to $G \setminus v$, of which it knows
only that it has rank-width at most $k$ (p. 20).

## Depends on

- [Rank-width at most $k$](../has-rank-width-at-most.md)
- [Pivot-minor](../is-pivot-minor.md)
- [$(m, g)$-connected graphs](is-mg-connected.md)

## Proof depends on

- [After deleting a vertex, or pivoting and deleting it, $(m, 2f)$-connectivity survives](mg-connected-after-deletion-or-pivot.md)
- [A side is $k$-branched when the other side has no lowering partition into three parts](k-branched-of-no-lowering-partition.md)
- [Submodularity of the ranks of submatrices](../submatrix-rank-submodular.md)
- [Local complementation preserves the cut-rank function](../cut-rank-local-complement.md)
- [Locally equivalent graphs have the same rank-width](../has-rank-width-at-most-iff.md)

## Sources

- S. Oum, *Rank-width and vertex-minors*, J. Combin. Theory Ser. B 95 (2005) 79–100; read in the author's revised preprint of 18 April 2005 (https://sangil.dimag.kr/pdf/vertexminor-revision.pdf), whose numbering is cited here, Lemma 5.3 and the function $g$, p. 20, with its proof, pp. 20–21; not confirmed against the published text.
