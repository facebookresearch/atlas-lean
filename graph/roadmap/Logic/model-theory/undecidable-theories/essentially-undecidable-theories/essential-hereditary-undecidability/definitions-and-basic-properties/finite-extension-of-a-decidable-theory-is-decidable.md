# Adding a sentence to a decidable theory preserves decidability

Let $L$ be a first-order language with a finite signature, equipped with a bijective coding of sentences by natural numbers computable in both directions so that the code of $\varphi \to \psi$ is computable from the codes of $\varphi$ and $\psi$. Let $U$ be a recursively enumerable theory in $L$ (as in [essentially hereditarily undecidable theory](essentially-hereditarily-undecidable-theory.md)) and let $\varphi$ be a sentence of $L$. If $U$ is decidable (its theorem-code set $U_{\mathfrak{p}}$ is [decidable by a multi-stack machine](../../../../../../TheoryOfComputation/computability/decidable-and-recognizable-predicates/tm2-decidable.md)), then the theory $U + \varphi$ obtained by adjoining $\varphi$ to $U$ is also decidable.

The statement includes the degenerate cases where $U$ or $U + \varphi$ is inconsistent.

## Depends on

- [Provability from a set of formulas](../../../../../first-order-logic/first-order-natural-deduction/provable.md)
- [Decidability by multi-stack machines](../../../../../../TheoryOfComputation/computability/decidable-and-recognizable-predicates/tm2-decidable.md)
- [Recognizability by multi-stack machines](../../../../../../TheoryOfComputation/computability/decidable-and-recognizable-predicates/tm2-recognizable.md)
- [Essentially hereditarily undecidable theory](essentially-hereditarily-undecidable-theory.md)

## Proof depends on

- [Deduction theorem](../../../../../first-order-logic/g-del-s-completeness-theorem/imp-of-insert.md)

## Sources

- A. Visser, "Essential hereditary undecidability", *Archive for Mathematical Logic* 63(5–6):529–562, 2024, <https://doi.org/10.1007/s00153-024-00911-y>; read in the publisher's open-access PDF, with its page numbers: Section 2.4, Theorem 12, p. 539.
- A. Tarski, A. Mostowski and R. M. Robinson, *Undecidable Theories*, North-Holland, 1953, Chapter I, Theorem 5 (not read; unverified); cited through Visser (2024), Section 2.4, p. 539.
