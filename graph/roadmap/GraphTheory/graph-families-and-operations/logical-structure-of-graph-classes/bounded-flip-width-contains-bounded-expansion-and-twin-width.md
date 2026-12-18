# Classes of bounded expansion, clique-width or twin-width have bounded flip-width

Let $\mathcal C$ be a class of finite simple graphs. If $\mathcal C$ has [bounded expansion](flip-width-containments/shallow-topological-density.md), bounded clique-width, or [bounded twin-width](flip-width-containments/twin-width.md), then it has bounded flip-width. That is, for each finite radius $r$ there is a number $k_r$ such that $\mathrm{fw}_r(G)\le k_r$ for every $G\in\mathcal C$.

## Proof

Toruńczyk obtains the bounded-expansion case from Theorem 5.6 (the forward direction of Theorem 2.5(3)) and the bounded-twin-width case from Theorem 7.1 (Theorem 2.7). For bounded clique-width, the opening of §7 notes that, as follows from Theorem 5.17, radius-$\infty$ flip-width is functionally equivalent to clique-width, so classes of bounded clique-width are examples of dense graph classes of bounded flip-width.

## Depends on

- [Bounded expansion via shallow topological minors](flip-width-containments/shallow-topological-density.md)
- [Clique-width at most $k$](../../planar-graphs-and-minors/graph-minors-and-width-parameters/rank-width-and-vertex-minors/has-clique-width-at-most.md)
- [Twin-width via red graphs](flip-width-containments/twin-width.md)
- [Flip-width](flip-width.md)

## Proof depends on

- [Bounded expansion implies bounded flip-width](flip-width-containments/bounded-expansion-implies-bounded-flip-width.md)
- [Infinite-radius flip-width and clique-width](flip-width-containments/infinite-radius-and-clique-width.md)
- [Bounded twin-width implies bounded flip-width](flip-width-containments/bounded-twin-width-implies-bounded-flip-width.md)

## Sources

- S. Toruńczyk, *Flip-width: Cops and Robber on dense graphs*, FOCS 2023, 663–700, doi:10.1109/FOCS57990.2023.00045; full version arXiv:2302.00352v3, Theorems 2.5(3), 2.6 and 2.7, and the opening of §7 for the clique-width consequence.
