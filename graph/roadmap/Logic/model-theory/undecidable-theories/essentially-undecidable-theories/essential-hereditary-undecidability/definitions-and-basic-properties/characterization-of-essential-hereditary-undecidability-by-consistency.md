# Characterization of essential hereditary undecidability by consistency

Let $L$ be a first-order language with a finite signature, equipped with a bijective computable coding of sentences by natural numbers, and let $U$ be a recursively enumerable theory in $L$. Then $U$ is [essentially hereditarily undecidable](essentially-hereditarily-undecidable-theory.md) if and only if for every recursively enumerable theory $W$ in $L$, whenever $U + W$ is [consistent](../../../../../first-order-logic/g-del-s-completeness-theorem/consistent.md), $W$ is undecidable (its theorem-code set $W_{\mathfrak{p}}$ is not [decidable by a multi-stack machine](../../../../../../TheoryOfComputation/computability/decidable-and-recognizable-predicates/tm2-decidable.md)).

In the degenerate case where $U$ is inconsistent, no theory $W$ in $L$ makes $U + W$ consistent, and both sides of the equivalence hold vacuously.

## Remarks

The source's claims beyond the statement above. Visser notes that the same characterization holds for any property $\mathcal{P}$ of theories: $U$ is essentially hereditarily $\mathcal{P}$ if and only if every recursively enumerable theory $W$ in the language of $U$ with $U + W$ consistent has property $\mathcal{P}$, crediting this observation to Taishi Kurahashi in correspondence (Section 3.1, p. 539 and footnote 5).

## Depends on

- [Essentially hereditarily undecidable theory](essentially-hereditarily-undecidable-theory.md)
- [Consistent set of formulas](../../../../../first-order-logic/g-del-s-completeness-theorem/consistent.md)
- [Decidability by multi-stack machines](../../../../../../TheoryOfComputation/computability/decidable-and-recognizable-predicates/tm2-decidable.md)
- [Recognizability by multi-stack machines](../../../../../../TheoryOfComputation/computability/decidable-and-recognizable-predicates/tm2-recognizable.md)

## Proof depends on

None.

## Sources

- A. Visser, "Essential hereditary undecidability", *Archive for Mathematical Logic* 63(5–6):529–562, 2024, <https://doi.org/10.1007/s00153-024-00911-y>; read in the publisher's open-access PDF, with its page numbers: Section 3.1, Theorem 13 and footnote 5, p. 539.
