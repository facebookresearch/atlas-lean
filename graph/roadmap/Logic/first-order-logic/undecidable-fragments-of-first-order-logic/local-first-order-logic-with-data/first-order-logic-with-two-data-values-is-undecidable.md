# First-order logic with two data values is undecidable

Satisfiability of first-order logic over finite structures whose nodes carry two data values, compared for equality value by value, is undecidable, already without unary predicates.

**Theorem (Janiczak).** The problem $\mathrm{DataSat}(\mathrm{dFO}, 2, \{{}_1{\sim}_1, {}_2{\sim}_2\})$ for [first-order logic with data](local-first-order-logic-with-data.md) is undecidable, even when $\Sigma = \emptyset$: no algorithm decides, given a sentence of $\mathrm{dFO}[2, \emptyset, \{{}_1{\sim}_1, {}_2{\sim}_2\}]$, whether some nonempty finite $2$-data structure satisfies it.

The relations ${}_1{\sim}_1$ and ${}_2{\sim}_2$ are two equivalence relations on the nodes. Conversely, any two equivalence relations on a nonempty finite set can be represented this way: for each relation, assign a distinct natural number to each of its classes as that coordinate’s value.

## Depends on

- [Local first-order logic with data](local-first-order-logic-with-data.md)
- [Decidability by multi-stack machines](../../../../TheoryOfComputation/computability/decidable-and-recognizable-predicates/tm2-decidable.md)

## Proof depends on

None.

## Sources

- B. Bollig, A. Sangnier and O. Stietel, "On the Satisfiability of Local First-Order Logics with Data", *Logical Methods in Computer Science* 20(3), 2024, paper 1, pp. 1:1–1:42, <https://doi.org/10.46298/lmcs-20(3:1)2024>; published version, <https://lmcs.episciences.org/13860/pdf>: Theorem 2.2, citing Janiczak, Theorem 1.
- A. Janiczak, "Undecidability of some simple formalized theories", *Fundamenta Mathematicae* 40:131–139, 1953, <https://doi.org/10.4064/fm-40-1-131-139>: Theorem 1, as cited by the first source.
