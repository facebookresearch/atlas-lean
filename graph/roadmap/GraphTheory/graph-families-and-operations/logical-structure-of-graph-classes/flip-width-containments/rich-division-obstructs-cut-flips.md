# Rich divisions obstruct radius-one cut flips

Let $G=(V,E,<)$ be a nonempty finite simple undirected graph equipped with a strict total order, and let $k\ge 1$ be an integer. A $(k+1)$-rich division is a pair of partitions $\mathcal L,\mathcal R$ of $V$ into nonempty order intervals, where an interval contains every vertex between any two of its members. For every part $A\in\mathcal L$ and every choice of at most $k+1$ parts of $\mathcal R$, at least $k+1$ vertices of $A$ must have pairwise distinct sets of neighbors outside the union of the chosen parts. The same requirement holds with $\mathcal L$ and $\mathcal R$ interchanged.

If $\operatorname{fw}^{<}_1(G)\le k$, then $G$ has no $(k+1)$-rich division.

## Depends on

- [Ordered cut-flip width](ordered-cut-flip-width.md)

## Proof depends on

- [Flip-width](../flip-width.md)

## Sources

- S. Toruńczyk, "Flip-width: Cops and Robber on dense graphs", FOCS (2023), doi:10.1109/FOCS57990.2023.00045; full version arXiv:2302.00352v3, Section 7, rich-division definition and first assertion of Lemma 7.5, pp. 30–31.
