# Comparison of binary flip-width and ordered cut-flip width

Let $G=(V,E,<)$ be a nonempty finite simple undirected graph equipped with a strict total order. Write $\operatorname{fw}_r(G)$ for the width of the flipper game on the binary structure with relations $E$ and $<$. In that game a width-$k$ move uses a single partition of $V$ into at most $k$ nonempty parts. For each relation separately it toggles membership on any chosen ordered pairs of parts, including pairs of a part with itself. Each move flips the original structure. For movement and isolation, use the undirected Gaifman graph: distinct vertices are adjacent when either binary relation holds in either direction. The runner moves at most $r$ edges in the preceding Gaifman graph (the original one in the first round), and the flipper wins by isolating the runner in the newly announced graph.

For every nonnegative integer $r$ and for $r=\infty$, with $3\infty+2=\infty$, one has

$$\sqrt{\operatorname{fw}_r(G)+1}\;\le\;\operatorname{fw}^{<}_r(G)+1\;\le\;\operatorname{fw}_{3r+2}(G)+1.$$

## Depends on

- [Flip-width](../flip-width.md)
- [Ordered cut-flip width](ordered-cut-flip-width.md)

## Proof depends on

- [Short paths between cuts in a flipped order](flipped-order-short-paths.md)

## Sources

- S. Toruńczyk, "Flip-width: Cops and Robber on dense graphs", FOCS (2023), doi:10.1109/FOCS57990.2023.00045; full version arXiv:2302.00352v3, Section 7, Lemma 7.2; Appendix B.4 for the binary game; Appendix G.2, Corollary G.3 and proof of Lemma 7.2.
