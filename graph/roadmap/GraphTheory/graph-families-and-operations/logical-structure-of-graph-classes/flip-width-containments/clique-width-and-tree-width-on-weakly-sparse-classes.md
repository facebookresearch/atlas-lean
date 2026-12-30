# Clique-width and tree-width on weakly sparse classes

Let $\mathcal C$ be a [weakly sparse](weak-sparsity.md) class of finite simple graphs. The members
of $\mathcal C$ all have
[clique-width at most $c$](../../../planar-graphs-and-minors/rank-width-and-vertex-minors/has-clique-width-at-most.md)
for some constant $c$ exactly when they all have
[tree-width at most $k$](../../../planar-graphs-and-minors/tree-width/has-treewidth-at-most.md)
for some constant $k$.

## Depends on

- [Weak sparsity](weak-sparsity.md)
- [Clique-width at most $k$](../../../planar-graphs-and-minors/rank-width-and-vertex-minors/has-clique-width-at-most.md)
- [Tree-width at most $k$](../../../planar-graphs-and-minors/tree-width/has-treewidth-at-most.md)

## Proof depends on

- [Rank-width is at most tree-width plus one](../../../planar-graphs-and-minors/rank-width-and-vertex-minors/has-rank-width-at-most-succ.md)
- [Clique-width is bounded by an exponential in rank-width (Oum–Seymour)](../../../planar-graphs-and-minors/rank-width-and-vertex-minors/has-clique-width-at-most-2.md)

## Expansion

A good expansion adds a page stating that the tree-width of a graph with no $K_{t,t}$ subgraph is bounded by a function of its clique-width and $t$.

## Sources

- S. Toruńczyk, *Flip-width: Cops and Robber on dense graphs*, FOCS 2023 (not read; unverified);
  read in arXiv:2302.00352v3: Section 6.2, p. 27 (where the source credits the equivalence of bounded
  clique-width and bounded tree-width on weakly sparse classes to Gurski and Wanke).
- F. Gurski and E. Wanke, "The tree-width of clique-width bounded graphs without $K_{n,n}$", in
  U. Brandes and D. Wagner (eds.), *Graph-Theoretic Concepts in Computer Science*, Springer, 2000,
  196–205 (not read; unverified).
