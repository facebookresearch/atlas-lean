# Infinite-radius flip-width and rank-width

A class of finite simple graphs has bounded rank-width if and only if its radius-$\infty$ flip-width is bounded. At radius $\infty$ the runner can move anywhere in its connected component of the previous flip. This is a single game parameter, not a family of bounds indexed by finite radii.

## Proof idea

A cut of rank at most $w$ has at most $2^w$ different rows in its adjacency matrix. Thus vertices on one side can be grouped by their neighborhoods on the other, and conversely. Complementing complete pairs of groups removes the crossing edges. Doing this at the successive branch points of a rank-decomposition confines the runner to smaller and smaller subtrees. Conversely, large rank-width supplies a well-linked set: no flip with few parts can separate enough of that set to prevent the runner from escaping.

## Depends on

- [Rank-width at most $k$](../../../planar-graphs-and-minors/graph-minors-and-width-parameters/rank-width-and-vertex-minors/has-rank-width-at-most.md)
- [Flip-width](../flip-width.md)

## Proof depends on

- [Cut-rank](../../../planar-graphs-and-minors/graph-minors-and-width-parameters/rank-width-and-vertex-minors/cut-rank.md)
- [Rank-decomposition](../../../planar-graphs-and-minors/graph-minors-and-width-parameters/rank-width-and-vertex-minors/rank-decomposition.md)

## Expansion

State the bounded-part flip for the three sides at a branch point (Appendix D). For the converse, link the well-linked-set obstruction to rank-width (Fact 5.18) and the two steps turning it into an infinite-radius runner strategy (Lemmas 5.19 and 5.16).

## Sources

- S. Toruńczyk, *Flip-width: Cops and Robber on dense graphs*, FOCS 2023; full version arXiv:2302.00352v3, Theorem 5.17, §5.3 and Appendix D.
