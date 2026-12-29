# A first-order sentence for tile matching

Let $S\subseteq\mathbb N^4$ be finite and nonempty, with each tuple giving the top, right, bottom, and left colors of a tile in that order. From $S$ one can compute a first-order sentence $\varphi_S$ in the vocabulary consisting of distinct binary symbols $H,V$ and a distinct unary symbol $P_t$ for each $t\in S$. For any structure $(A,H,V)$, an expansion satisfies $\varphi_S$ exactly when each element of $A$ belongs to exactly one of the predicates $P_t$, and the assigned tiles obey both matching rules: along each ordered pair in $H$, the first tile's right color equals the second tile's left color; along each ordered pair in $V$, the first tile's top color equals the second tile's bottom color.

## Depends on

None.

## Proof depends on

None.

## Sources

- A. Kuusisto, J. Meyers and J. Virtema, "Undecidable First-Order Theories of Affine Geometries", Logical Methods in Computer Science 9(4), paper 26 (2013), doi:10.2168/LMCS-9(4:26)2013, arXiv:1310.8200v3, Section 2.4 and Lemma 2.5, pp. 7–8.
