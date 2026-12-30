# Guarded tile constraints for a sentence characterizing grids

Take all models to be nonempty. Let $\gamma$ be a first-order sentence over a finite relational signature with distinct binary symbols $F,G$. Suppose it characterizes grids in the following sense:

- For every positive integer $r$, some [square torus grid](../local-first-order-logic-with-data/undecidability-with-two-data-values/torus-grid.md) of side a positive multiple of $r$ expands to a model of $\gamma$, with $F,G$ the horizontal and vertical successors.
- For every nonempty model $A$ of $\gamma$ there is a map $h:\mathbb N^2\to A$, not necessarily injective, such that for all $i,j\in\mathbb N$,

    $$
    F^A(h(i,j),h(i+1,j))\quad\text{and}\quad G^A(h(i,j),h(i,j+1)).
    $$

**Lemma (Grädel).** Given a finite [grid tiling system](grid-tiling-system.md) $\mathcal C=(C,H,V)$, one can compute an equality-free [guarded](guarded-fragment.md) sentence $\chi_{\mathcal C}$ over $F,G$ and one fresh unary predicate per tile, using only two variable names and allowing guarded blocks binding both names, such that:

- If $\mathcal C$ admits a [periodic tiling](periodic-natural-number-grid-tiling.md) of $\mathbb N^2$, then $\gamma\land\chi_{\mathcal C}$ has a finite model.
- If $\gamma\land\chi_{\mathcal C}$ has a model, then $\mathcal C$ admits a [tiling](natural-number-grid-tiling.md) of $\mathbb N^2$.

Here $\chi_{\mathcal C}$ requires at most one tile label per element. Each $F$-edge must have its endpoints labelled by an ordered pair in $H$, and each $G$-edge by a pair in $V$. An empty set of allowed pairs forbids all edges of the corresponding kind.

## Depends on

- [Guarded fragment of first-order logic](guarded-fragment.md)
- [The torus grid](../local-first-order-logic-with-data/undecidability-with-two-data-values/torus-grid.md)
- [Grid tiling system](grid-tiling-system.md)
- [Tiling of the natural-number grid](natural-number-grid-tiling.md)
- [Periodic tiling of the natural-number grid](periodic-natural-number-grid-tiling.md)

## Proof depends on

- [Domino systems on square tori](../../../modal-logic/undecidable-modal-logics/elementary-modal-logics/square-torus-domino-tiling.md)
- [Periodic tilings on every common multiple torus](periodic-tilings-on-every-common-multiple-torus.md)
- [Guarded labels on the endpoints of grid edges](guarded-labels-on-the-endpoints-of-grid-edges.md)
- [Grid tilings from square completion](grid-tilings-from-square-completion.md), only the pullback assertion for a given grid map, applied on the set of edge endpoints.
- A positive common multiple of two positive integers is given by their product. Interpreting fresh unary symbols leaves satisfaction of sentences in the old signature unchanged.

## Expansion

Check the two-name block convention against the source. Use the product of the periods in the torus hypothesis. In the reverse direction restrict to the endpoints of edges before pulling back the labels: every grid image point has an outgoing horizontal edge, even when the grid map identifies points. No square completion assumption on the whole model is needed.

## Sources

- E. Grädel, *On the restraining power of guards*, Journal of Symbolic Logic 64(4):1719–1742, 1999, doi:10.2307/2586808; author's July 1998 revision, §5.1, Definitions 5.4–5.5 and the grids preceding Lemma 5.7, p. 21, and the two implications and tile sentence in the proof of Lemma 5.7, p. 22.
