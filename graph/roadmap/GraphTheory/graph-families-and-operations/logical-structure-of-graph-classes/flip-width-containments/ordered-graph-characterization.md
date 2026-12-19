# The converse for ordered graphs

For a class of finite **ordered graphs** $(V,E,<)$, bounded twin-width is equivalent to bounded flip-width. The latter means a separate uniform bound for each finite radius. Both widths are taken on the structure with its edge relation **and its specified total order**, not on the graph obtained by forgetting the order.

In the binary-structure flipper game a single partition into at most $k$ parts serves both relations. For each relation, its truth value can be toggled on selected ordered pairs of parts. Movement uses the undirected Gaifman graph of the previous flip: distinct vertices are neighbors when a flipped relation contains the pair in either direction. Forgetting the order before the game changes this adjacency.

## Depends on

- [Twin-width via red graphs](twin-width.md)
- [Flip-width](../flip-width.md)

## Expansion

For the forward implication, extend the uncontraction strategy of Theorem 7.1 to binary structures, testing homogeneity for both the edge relation and the order. For the converse, Lemma 7.2 bounds radius-one ordered cut-flip width by radius-five binary-structure flip-width, and the runner argument in Lemma 7.5 turns a radius-one cut-flip bound of $k$ into exclusion of $(k+1)$-rich divisions. To conclude, use the rich-division theorem cited in Section 7 (Theorem 21 of [BGOdM+22]) to bound the twin-width of the ordered structure in terms of the excluded richness parameter. The radius-one bound here is for the cut-flip game, not the ordinary graph game.

## Proof depends on

- [Comparison of binary flip-width and ordered cut-flip width](ordered-flip-width-comparison.md)
- [Rich divisions obstruct radius-one cut flips](rich-division-obstructs-cut-flips.md)

## Sources

- S. Toruńczyk, *Flip-width: Cops and Robber on dense graphs*, FOCS 2023; full version arXiv:2302.00352v3, Theorem 2.8 and §7, Theorem 7.3 (conditions 1 and 2); §7 and Appendix B.4 for the binary-structure game.
