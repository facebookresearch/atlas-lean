# A graph of tree-width at most $k$ is $k$-degenerate

Let $G$ be a finite simple graph and $k$ a natural number. If $G$ has
[tree-width at most $k$](../../../planar-graphs-and-minors/tree-width/has-treewidth-at-most.md),
then $G$ is
[$k$-degenerate](../../../graph-coloring/part-01/degeneracy-and-greedy-coloring/is-degenerate.md):
every nonempty set $W$ of vertices of $G$ contains a vertex with at most $k$ neighbors in $W$.

## Depends on

- [Tree-width at most $k$](../../../planar-graphs-and-minors/tree-width/has-treewidth-at-most.md)
- [Degenerate graph](../../../graph-coloring/part-01/degeneracy-and-greedy-coloring/is-degenerate.md)

## Proof depends on

None.

## Expansion

A good expansion adds a page stating that the radius-one cop-width of a graph is its degeneracy
plus one, a page stating that its radius-$\infty$ cop-width is its tree-width plus one, and a page
stating that the radius-$r$ cop-width does not decrease as $r$ grows, with cop-width as in
[Bounding flip-width by cop-width](../flip-width-cop-bound.md).

## Sources

- S. Toruńczyk, *Flip-width: Cops and Robber on dense graphs*, FOCS 2023 (not read; unverified);
  read in arXiv:2302.00352v3: the end of Section 4, p. 19, with Theorems 2.1 and 2.2, p. 4 (the
  source credits Theorem 2.1 to Seymour and Thomas, and proves Theorem 2.2 as Theorem 4.4, p. 17).
