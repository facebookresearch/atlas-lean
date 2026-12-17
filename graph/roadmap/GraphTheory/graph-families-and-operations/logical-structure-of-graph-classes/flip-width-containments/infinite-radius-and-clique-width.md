# Infinite-radius flip-width and clique-width

For any class $\mathcal C$ of finite simple graphs, clique-width is bounded on $\mathcal C$ if and only if $\mathrm{fw}_\infty$ is bounded on $\mathcal C$. No biclique exclusion is required.

## Proof

If clique-width is bounded by $c$, then rank-width is at most $c$, so the rank-width characterization bounds $\mathrm{fw}_\infty$. Conversely, if $\mathrm{fw}_\infty$ is bounded, the same characterization supplies a common rank-width bound $w$. Every member of the class then has clique-width at most $2^{w+1}-1$.

## Depends on

- [Clique-width at most $k$](../../../planar-graphs-and-minors/graph-minors-and-width-parameters/rank-width-and-vertex-minors/has-clique-width-at-most.md)
- [Flip-width](../flip-width.md)

## Proof depends on

- [Infinite-radius flip-width and rank-width](infinite-radius-and-rank-width.md)
- [Rank-width is at most clique-width](../../../planar-graphs-and-minors/graph-minors-and-width-parameters/rank-width-and-vertex-minors/has-rank-width-at-most-2.md)
- [Clique-width is bounded by an exponential in rank-width](../../../planar-graphs-and-minors/graph-minors-and-width-parameters/rank-width-and-vertex-minors/has-clique-width-at-most-2.md)

## Sources

- S. Toruńczyk, *Flip-width: Cops and Robber on dense graphs*, FOCS 2023; full version arXiv:2302.00352v3, Theorem 2.6 and §5.3, Theorem 5.17 with the Oum–Seymour inequalities immediately following it.
