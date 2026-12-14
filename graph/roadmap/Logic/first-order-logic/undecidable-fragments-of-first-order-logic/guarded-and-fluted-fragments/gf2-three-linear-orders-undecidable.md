# The two-variable guarded fragment with three linear orders is undecidable

Satisfiability and finite satisfiability are undecidable for two-variable guarded formulas with three binary symbols interpreted as linear orders; the result holds even with order symbols only in guards, when ordinary binary predicates are allowed.

**Theorem (Kieroński).** For the [two-variable guarded fragment](two-variable-guarded-fragment.md) $\mathrm{GF}^2$ extended with three special symbols interpreted as linear orders, both the satisfiability problem and the finite satisfiability problem are undecidable. This remains true when order symbols occur only in guards and ordinary binary relation symbols are allowed.

## Depends on

- [Two-variable guarded fragment](two-variable-guarded-fragment.md)
- [Two-variable logic and its counting extension](../two-variable-logic-and-its-extensions/two-variable-logic-and-its-counting-extension.md)
- [Decidability by multi-stack machines](../../../../TheoryOfComputation/computability/decidable-and-recognizable-predicates/tm2-decidable.md)

- [Grid-like models make two-variable logic undecidable](grid-like-models-make-two-variable-logic-undecidable.md)

## Proof depends on

None.

## Proof sketch

Sections 2.2–2.3 use a $4 \times 6$ repeating pattern of unary predicates for the infinite grid. Sections 2.4–2.5 refine the sentence using additional unary markers, obtaining a sentence that holds in expansions of the infinite grid and of every torus of side $12k$, $k \ge 1$. All its models with three linear orders are grid-like, so Lemma 3 applies. Theorem 6 encodes the grid relations using the orders and unary symbols.

Totality lets the two orientations of an order atom serve as guards. To restrict each order $\le_i$ to guards, use a separate fresh ordinary binary symbol $R_i$. The formula $\forall xy(x \le_i y \to (x \ne y \to (R_i(x,y) \land \neg R_i(y,x)))) \land \forall x\,R_i(x,x)$ forces $R_i$ to equal $\le_i$. Replace the unguarded occurrences of the order by $R_i$. This last step uses extra binary symbols, as Corollary 7 explicitly notes.

## Sources

- E. Kieroński, "Decidability issues for two-variable logics with several linear orders", in *Computer Science Logic (CSL 2011)*, Leibniz International Proceedings in Informatics 12, Schloss Dagstuhl, 2011, pp. 337–351, doi:[10.4230/LIPIcs.CSL.2011.337](https://doi.org/10.4230/LIPIcs.CSL.2011.337); §§2.1–2.6: Lemmas 2 and 3, the infinite and finite grid constructions, Theorem 6, and Corollary 7 with the guard-only encoding.
