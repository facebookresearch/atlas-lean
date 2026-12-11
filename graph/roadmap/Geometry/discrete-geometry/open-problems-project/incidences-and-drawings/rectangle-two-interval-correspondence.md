# Encoding rectangle piercing by separated 2-intervals

For each rectangle $R$ in a finite family $\mathcal R$ of closed axis-parallel rectangles, form $J_R$ by placing its $x$-projection on a copy $L_x$ of the real line and its $y$-projection on a disjoint copy $L_y$, and taking their union. Write $\mathcal H=\{J_R:R\in\mathcal R\}$. Then

$$
\alpha(\mathcal R)=\nu(\mathcal H),\qquad \lambda(\mathcal R)=\tau(\mathcal H).
$$

Indeed, $J_R$ and $J_S$ are disjoint exactly when the two rectangles have disjoint projections on both axes. A point $s$ on $L_x$ hits $J_R$ exactly when the **vertical** line $x=s$ meets $R$; a point $t$ on $L_y$ does so exactly when the **horizontal** line $y=t$ meets $R$. This gives a size-preserving correspondence in both directions between point transversals and line piercing sets, including hits at endpoints.

## Depends on

- [Independence of axis-parallel rectangles](rectangle-projection-independence.md).
- [Horizontal and vertical line piercing](axis-parallel-line-piercing.md).
- [Separated 2-intervals and their transversals](separated-two-intervals.md).

## Proof depends on

No additional result: disjointness and incidence are tested on the two labeled projections.

## Sources

- V. Vatter, [*An Erdős–Hajnal analogue for permutation classes*](https://doi.org/10.46298/dmtcs.1328), pp. 3–4, Figure 2 and the paragraphs between Theorem 3 and Corollary 4, before moving lines off endpoints to slice interiors.
