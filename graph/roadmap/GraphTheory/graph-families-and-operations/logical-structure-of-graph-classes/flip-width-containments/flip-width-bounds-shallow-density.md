# Flip-width and degeneracy bound shallow topological density

For each integer $r\ge 1$ and integers $k,d\ge 0$, there is a finite $D(r,k,d)$ with the following property. If a finite simple graph $G$ is $d$-degenerate and $\mathrm{fw}_r(G)\le k$, every nonempty graph $H$ with a subdivision in $G$ whose edge paths have length at most $r$ has average degree at most $D(r,k,d)$. In the depth convention for shallow topological minors this bounds $\widetilde\nabla_{r-1}(G)$, not $\widetilde\nabla_r(G)$.

## Depends on

- [Flip-width](../flip-width.md)
- [Degenerate graph](../../../graph-coloring/part-01/degeneracy-and-greedy-coloring/is-degenerate.md)
- [Shallow topological density](shallow-topological-density.md)

## Expansion

Separate the density reduction for variable-length subdivisions to **induced exact** subdivisions (Lemma 6.5 and Corollary 6.6) from the runner strategy on an exact subdivision of a graph of large minimum degree (Proposition 6.7). The latter alone does not bound the density of all shallow topological minors.

## Sources

- S. Toruńczyk, *Flip-width: Cops and Robber on dense graphs*, FOCS 2023; full version arXiv:2302.00352v3, Theorem 6.4 and its proof in §6.2; Appendix F for Proposition 6.7. The statement here uses only the boundedness conclusion.
