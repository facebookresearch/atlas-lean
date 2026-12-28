# The two-variable guarded fragment with three linear orders is undecidable

Satisfiability and finite satisfiability are undecidable for two-variable guarded sentences with three binary symbols interpreted as linear orders, even when the order symbols occur only as guards.

**Theorem (Kieroński).** Consider the [two-variable guarded fragment](two-variable-guarded-fragment.md) $\mathrm{GF}^2$ extended with three special binary symbols $\le_1, \le_2, \le_3$ whose prescribed interpretations are linear orders (reflexive, antisymmetric, transitive and total relations), all other unary and binary symbols being interpreted arbitrarily. There is no algorithm that decides, given a $\mathrm{GF}^2$ sentence, whether it has a model in which $\le_1, \le_2, \le_3$ are linear orders, and none that decides whether it has such a finite model. Both problems remain undecidable for the sentences in which $\le_1, \le_2, \le_3$ occur only in guard positions.

## Remarks

The source's claims beyond the statement above. Besides the linear orders, further binary symbols are needed for the version with the orders only in guards: if all other symbols are unary and the orders occur only as guards, satisfiability and finite satisfiability are decidable in NExpTime for any number of linear orders (Kieroński, Corollaries 7, 12 and 14, Sections 2.6 and 3, pp. 348–350). In the overview of Kieroński and Tendera, $\mathrm{GF}^2$ with one linear order is NExpTime-complete (Otto) and, with two linear orders, finite satisfiability is in 2-NExpTime (Zeume and Harwath) while decidability of satisfiability is marked open in that overview (arXiv:1611.03267v3, 2 January 2018); among the special relations considered there, linear orders form an exception, since the undecidability for three linear orders carries over to the case where the orders occur only as guards (Section 1 and Table I, pp. 2–3).

## Depends on

- [Two-variable guarded fragment](two-variable-guarded-fragment.md)
- [Two-variable logic and its counting extension](../two-variable-logic-and-its-extensions/two-variable-logic-and-its-counting-extension.md)
- [Decidability by multi-stack machines](../../../../TheoryOfComputation/computability/decidable-and-recognizable-predicates/tm2-decidable.md)

## Proof depends on

- [Two-variable logic with three linear orders is undecidable](../two-variable-logic-and-its-extensions/fo2-with-three-linear-orders-is-undecidable.md)
- [A two-variable sentence forcing grid-likeness with three linear orders](../two-variable-logic-and-its-extensions/fo2-sentence-forcing-grids-with-three-linear-orders.md)
- [Two-variable sentences characterizing grids make two-variable logic undecidable](../two-variable-logic-and-its-extensions/grid-characterizing-sentences-make-fo2-undecidable.md)

## Sources

- E. Kieroński, "Decidability issues for two-variable logics with several linear orders", in *Computer Science Logic (CSL 2011)*, Leibniz International Proceedings in Informatics 12, Schloss Dagstuhl, 2011, pp. 337–351, doi:[10.4230/LIPIcs.CSL.2011.337](https://doi.org/10.4230/LIPIcs.CSL.2011.337): Section 2.6, the definition of the guarded fragment, the two rewritings that make the sentences of the proof guarded and restrict the orders to guards, and Corollary 7 (pp. 347–348); Section 3, Corollaries 12 and 14 (p. 350).
- E. Kieroński and L. Tendera, "Finite satisfiability of the two-variable guarded fragment with transitive guards and related variants", *ACM Transactions on Computational Logic* 19(2), Article 8, 2018, doi:[10.1145/3174805](https://doi.org/10.1145/3174805); read in the authors' version, arXiv:1611.03267v3, whose numbering and pages are used here: Section 1 and Table I, rows "1 linear order", "2 linear orders" and "3 linear orders" with the note under the table (pp. 2–3).
