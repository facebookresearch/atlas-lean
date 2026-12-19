# List edge coloring of a bipartite multigraph with an added parallel bundle

**Theorem (McDonald, Theorem 3, p. 5).** Let $G$ be obtained from a finite loopless bipartite multigraph by adding $m\geq 1$ edges joining the same two distinct vertices. Let $k=\chi'(G)$ be the chromatic index of the resulting multigraph. If $m\leq\lfloor(k+1)/2\rfloor$, then its incidence line multigraph $L(G)$ admits a proper Galvin orientation with respect to $k$. Consequently, its list chromatic index satisfies $\chi'_\ell(G)=\chi'(G)$. In particular, the multiplicity condition is automatic for one added edge.

## Proof idea

The Galvin orientation uses a partition $(U,D)$ of the vertices of $G$ and a proper edge coloring: at a shared endpoint in $U$, arcs point from lower to higher colors, and at a shared endpoint in $D$, they point from higher to lower colors. If $G$ remains bipartite, take $(U,D)$ to be a bipartition. The [bipartite construction](galvin-orientation.md), its [outdegree bound](galvin-outdegrees.md), and its [kernel-perfectness](galvin-kernel-perfectness.md) give a proper Galvin orientation with respect to $k$.

Otherwise, McDonald's construction places both endpoints of the added edges in $D$, with all original edges crossing between $D$ and $U$. It relabels an optimal edge coloring so that the added edges have colors $1,\ldots,m$. An added edge of color $i$ has at most $i-1$ outgoing arcs at each endpoint, because only lower colors contribute there and each occurs at most once at that endpoint. Its total outdegree is therefore at most $2(i-1)\leq 2(m-1)\leq k-1$, using $i\leq m\leq\lfloor(k+1)/2\rfloor$. The proof of Theorem 3 checks kernel-perfectness for this orientation.

In both cases, the [kernel lemma](kernel-lemma.md) gives the upper bound on the list chromatic index, and [constant lists](constant-edge-lists.md) give the reverse inequality.

## Depends on

- [Chromatic index of a loopless multigraph](../multigraph-chromatic-index.md)
- [List chromatic index of a loopless multigraph](../multigraph-list-chromatic-index.md)
- [Proper Galvin orientations of line multigraphs](proper-galvin-orientations.md)

## Proof depends on

- [Galvin's orientation for a bipartite multigraph](galvin-orientation.md)
- [Outdegrees in Galvin's bipartite orientation](galvin-outdegrees.md)
- [Kernel-perfectness of Galvin's bipartite orientation](galvin-kernel-perfectness.md)
- [The kernel lemma for list edge coloring](kernel-lemma.md)
- [The chromatic index is a lower bound for the list chromatic index](constant-edge-lists.md)

## Sources

- J. McDonald, [On Galvin orientations of line graphs and list-edge-colouring](https://arxiv.org/abs/1508.01820v1), §2, Theorem 3 and proof, p. 5 (the added-edge construction and multiplicity bound); §2, pp. 3–4 (the orientation rule, bipartite case, outdegree bound, and list-coloring implication); §1, pp. 1–2 (the reverse inequality and Lemma 1).
