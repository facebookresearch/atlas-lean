# Size bound for minimal graphs of rank-width greater than $k$ for pivot-minors

Let $k \ge 1$. If a finite simple graph $G$ does not have
[rank-width at most](../has-rank-width-at-most.md) $k$, but every
[proper pivot-minor](../is-pivot-minor.md) of $G$ has rank-width at most $k$, then $G$ has at most
$(6^{k+1} - 1)/5$ vertices.

The source's proof picks a vertex $v$ and a neighbour $w$ of it ($G$ is connected by
[the connectivity lemma](minimal-non-k-is-mg-connected.md)). Replacing $G$ by $G \wedge vw$ if
necessary, it arranges by [the deletion lemma for connectivity](mg-connected-after-deletion-or-pivot.md) that
$G \setminus v$ is $(k + 1, 2g)$-connected, with $g(n) = (6^n - 1)/5$. The replacement keeps the
hypotheses, as [locally equivalent graphs have the same rank-width](../has-rank-width-at-most-iff.md)
(Corollary 2.7, p. 8). As $G \setminus v$ has
rank-width at most $k$, its vertex set has a partition $(X_1, X_2)$ with cut-rank at most $k$ and
both parts of size at least $(|V(G)| - 1)/3$, a step the source gives without details. The
connectivity bounds one part by $2 g(k)$, so $|V(G)| \le 6 g(k) + 1 = g(k + 1)$.

## Depends on

- [Rank-width at most $k$](../has-rank-width-at-most.md)
- [Pivot-minor](../is-pivot-minor.md)

## Proof depends on

- [Minimal graphs of rank-width greater than $k$ for pivot-minors are $(k + 1, g)$-connected](minimal-non-k-is-mg-connected.md)
- [After deleting a vertex, or pivoting and deleting it, $(m, 2f)$-connectivity survives](mg-connected-after-deletion-or-pivot.md)
- [Locally equivalent graphs have the same rank-width](../has-rank-width-at-most-iff.md)

## Sources

- S. Oum, *Rank-width and vertex-minors*, J. Combin. Theory Ser. B 95 (2005) 79–100; read in the author's revised preprint of 18 April 2005 (https://sangil.dimag.kr/pdf/vertexminor-revision.pdf), whose numbering is cited here, Theorem 5.4, p. 21, with its proof; not confirmed against the published text.
