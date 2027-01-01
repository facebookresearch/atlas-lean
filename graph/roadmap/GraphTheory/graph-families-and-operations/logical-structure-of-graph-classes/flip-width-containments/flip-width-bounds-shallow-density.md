# Flip-width and degeneracy bound shallow topological density

For each integer $r\ge 1$ and integers $k,d\ge 0$, there is a finite $D(r,k,d)$ with the following property. If a finite simple graph $G$ is $d$-degenerate and $\mathrm{fw}_r(G)\le k$, every nonempty graph $H$ with a subdivision in $G$ whose edge paths have length at most $r$ has average degree at most $D(r,k,d)$. In the depth convention for shallow topological minors this bounds $\widetilde\nabla_{r-1}(G)$, not $\widetilde\nabla_r(G)$.

## Depends on

- [Flip-width](../flip-width.md)
- [Degenerate graph](../../../graph-coloring/part-01/degeneracy-and-greedy-coloring/is-degenerate.md)
- [Shallow topological density](shallow-topological-density.md)

## Expansion

For the density reduction, supply the one-depth comparison of Lemma 6.5 and its iteration as in Corollary 6.6, retaining the depth-zero contribution. At radius $r=1$, depth zero is the entire bound.

For Proposition 6.7, supply the matching preservation and layered-path reachability steps (Corollary F.2 and Lemma F.3), then verify that in every $k$-flip of the exact subdivision, all but at most $k$ principal vertices can reach strictly more than $k$ principal vertices within radius $r$, counting the starting vertex only once. The general hideout lemma then gives the runner win.

To combine the two steps, pass from large average degree to large minimum degree in the base graph while retaining an induced exact subdivision at each positive depth $t<r$. Apply the runner obstruction at radius $t+1$ using monotonicity in the radius and under induced subgraphs, then apply the density reduction. The runner obstruction alone does not bound shallow topological minors whose edge paths have varying lengths.

## Proof depends on

- [Induced exact-subdivision density](induced-exact-subdivision-density.md)
- [A hideout gives a flip-width lower bound](hideout-implies-large-flip-width.md)
- [Neighborhood transfer under a flip of a bipartite graph](bipartite-flip-neighbor-transfer.md)
- [Flip-width does not increase on induced subgraphs](../flip-width-induced-subgraphs.md)

## Sources

- S. Toruńczyk, *Flip-width: Cops and Robber on dense graphs*, FOCS 2023; full version arXiv:2302.00352v3, Theorem 6.4 and its proof in §6.2; Appendix F for Proposition 6.7. The statement here uses only the boundedness conclusion.
