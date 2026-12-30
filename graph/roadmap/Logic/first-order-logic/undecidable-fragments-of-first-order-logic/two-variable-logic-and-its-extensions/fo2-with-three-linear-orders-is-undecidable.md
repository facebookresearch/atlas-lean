# Two-variable logic with three linear orders is undecidable

Over structures in which three binary symbols are interpreted as linear orders, satisfiability and finite satisfiability of two-variable first-order sentences are undecidable; two-variable logic is even a conservative reduction class there.

Here a *linear order* is a reflexive, antisymmetric, transitive and total binary relation, that is, a [partial order](../../../../Order/ordered-sets/preorders-partial-orders-and-bounds/partial-order.md) in which any two elements are comparable. Let $\mathcal C$ be the class of all structures, over relational signatures of unary and binary symbols containing three distinguished binary symbols $\le_1, \le_2, \le_3$, in which $\le_1, \le_2, \le_3$ are linear orders and all other symbols are interpreted arbitrarily: the setting of the logic $\mathrm{FO}^2(\le_1, \le_2, \le_3)$ of [two-variable logic](two-variable-logic-and-its-counting-extension.md).

**Theorem (Kieroński).** There is no algorithm that decides, given an $\mathrm{FO}^2$ sentence, whether it has a model in $\mathcal C$, and none that decides whether it has a finite model in $\mathcal C$. Moreover, $\mathrm{FO}^2$ is a conservative reduction class over $\mathcal C$: there is a computable map $T$ from first-order sentences to $\mathrm{FO}^2$ sentences such that every first-order sentence $\theta$ has a model if and only if $T(\theta)$ has a model in $\mathcal C$, and has a finite model if and only if $T(\theta)$ has a finite model in $\mathcal C$.

## Remarks

The source's claims beyond the statement above. The theorem holds even when $\le_1, \le_2, \le_3$ are the only symbols that are not unary, since the grid relations used in the proof can be simulated using unary predicates together with the orders (Theorem 6, Section 2.6, p. 347). It sharpens an earlier undecidability result of Otto for eight linear orders (abstract, p. 337; Section 1, p. 338).

## Depends on

- [Two-variable logic and its counting extension](two-variable-logic-and-its-counting-extension.md)
- [Partially ordered set](../../../../Order/ordered-sets/preorders-partial-orders-and-bounds/partial-order.md)
- [Decidability by multi-stack machines](../../../../TheoryOfComputation/computability/decidable-and-recognizable-predicates/tm2-decidable.md)

## Proof depends on

- [Two-variable sentences characterizing grids make two-variable logic undecidable](grid-characterizing-sentences-make-fo2-undecidable.md)
- [A two-variable sentence forcing grid-likeness with three linear orders](fo2-sentence-forcing-grids-with-three-linear-orders.md)

## Sources

- E. Kieroński, "Decidability issues for two-variable logics with several linear orders", in *Computer Science Logic (CSL 2011)*, Leibniz International Proceedings in Informatics 12, Schloss Dagstuhl, 2011, pp. 337–351, doi:[10.4230/LIPIcs.CSL.2011.337](https://doi.org/10.4230/LIPIcs.CSL.2011.337): the abstract, Section 2.1 (the plan of the proof, pp. 339–340) and the conclusion of Section 2.5 (p. 347).
