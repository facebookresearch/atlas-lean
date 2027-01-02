# A two-variable sentence forcing grid-likeness with three linear orders

There is a two-variable sentence with three binary symbols interpreted as linear orders, two grid relations and unary predicates that holds in expansions of the plane grid and of all torus grids of side divisible by 12, and all of whose models with three linear orders are grid-like.

Here a *linear order* is a reflexive, antisymmetric, transitive and total binary relation, that is, a [partial order](../../../../Order/ordered-sets/preorders-partial-orders-and-bounds/partial-order.md) in which any two elements are comparable.

**Lemma (Kieroński).** There is an $\mathrm{FO}^2$ sentence $\eta'$, over a signature consisting of three binary symbols $\le_1, \le_2, \le_3$, two further binary symbols $H$ and $V$, and finitely many unary symbols, with the following properties:

1. the grid $\mathcal G_{\mathbb Z}$ on $\mathbb Z \times \mathbb Z$ can be expanded, keeping its domain and its relations $H$ and $V$, to a model of $\eta'$ in which $\le_1, \le_2, \le_3$ are linear orders;
2. for every integer $k \ge 1$, the $12k \times 12k$ [torus grid](../local-first-order-logic-with-data/undecidability-with-two-data-values/torus-grid.md) $\mathcal G_{12k}$ can be expanded in the same way to a model of $\eta'$ in which $\le_1, \le_2, \le_3$ are linear orders;
3. every model of $\eta'$ in which $\le_1, \le_2, \le_3$ are linear orders is [grid-like](grid-like-structures.md).

## Remarks

The source's claims beyond the statement above. Kieroński notes that $\eta'$ meets all the assumptions of [the criterion for undecidability](grid-characterizing-sentences-make-fo2-undecidable.md) for structures with three linear orders (Section 2.1, p. 340).

## Depends on

- [Two-variable logic and its counting extension](two-variable-logic-and-its-counting-extension.md)
- [Partially ordered set](../../../../Order/ordered-sets/preorders-partial-orders-and-bounds/partial-order.md)
- [The torus grid](../local-first-order-logic-with-data/undecidability-with-two-data-values/torus-grid.md)
- [Grid-like structures](grid-like-structures.md)

## Proof depends on

- [Successors and complete horizontal adjacency give a homomorphism from the quadrant grid](successors-and-complete-adjacency-give-a-quadrant-grid.md)
- [A bi-binary structure with successors and complete horizontal adjacency is grid-like](../local-first-order-logic-with-data/undecidability-with-two-data-values/completeness-and-progress-imply-grid-like.md)

## Sources

- E. Kieroński, "Decidability issues for two-variable logics with several linear orders", in *Computer Science Logic (CSL 2011)*, Leibniz International Proceedings in Informatics 12, Schloss Dagstuhl, 2011, pp. 337–351, doi:[10.4230/LIPIcs.CSL.2011.337](https://doi.org/10.4230/LIPIcs.CSL.2011.337): Sections 2.2–2.5 (pp. 340–347), with the expansion of $\mathcal G_{\mathbb Z}$ and Observation 4 (Section 2.2), the sentence $\eta$ (Section 2.3), its grid-likeness argument from Lemma 2 (Section 2.4), and the expansions of the tori of side $12k$, Observation 5 and the sentence $\eta'$ (Section 2.5).
