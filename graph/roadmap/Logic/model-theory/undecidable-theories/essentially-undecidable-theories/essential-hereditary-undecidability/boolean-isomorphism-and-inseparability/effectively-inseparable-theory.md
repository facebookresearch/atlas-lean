# Effectively inseparable theory

Let $U$ be a [consistent](../../../../../first-order-logic/g-del-s-completeness-theorem/consistent.md) recursively enumerable first-order theory in a finite signature $L$ (with axiom codes [recognizable by a multi-stack machine](../../../../../../TheoryOfComputation/computability/decidable-and-recognizable-predicates/tm2-recognizable.md), under a bijective computable coding of $L$-sentences by natural numbers). Write $U_{\mathfrak{p}} = \{\ulcorner \varphi \urcorner \mid U \vdash \varphi\}$ and $U_{\mathfrak{r}} = \{\ulcorner \varphi \urcorner \mid U \vdash \neg \varphi\}$ for the sets of codes of theorems and refutable sentences of $U$ under classical first-order [provability](../../../../../first-order-logic/first-order-natural-deduction/provable.md). The theory $U$ is *effectively inseparable* when $U_{\mathfrak{p}}$ and $U_{\mathfrak{r}}$ are [effectively inseparable sets](../../../../../propositional-logic/intuitionistic-many-valued-and-substructural-logics/undecidable-substructural-calculi/commutative-action-logic/effectively-inseparable-sets.md) (with respect to the enumeration $(W_u)_{u \in \mathbb{N}}$ fixed on that page).

The definition applies to consistent recursively enumerable theories, as in Section 2.4 of the source.

## Remarks

The source's claims beyond the statement above. Visser notes that the partial recursive witnessing function $\Phi$ for effective inseparability can always be taken to be total (Section 2.4, p. 538). Visser states Pour-El's theorem that a consistent RE theory is effectively inseparable if and only if it is effectively essentially undecidable (Section 2.4, Theorem 9, p. 538, citing Boykan Pour-El 1968 (not read; unverified)), and Pour-El and Kripke's theorem that any two effectively inseparable RE theories are recursively Boolean isomorphic (Theorem 10, p. 538, citing Boykan Pour-El and Kripke 1967, Theorem 2 (not read; unverified)).

## Depends on

- [Provability from a set of formulas](../../../../../first-order-logic/first-order-natural-deduction/provable.md)
- [Consistent set of formulas](../../../../../first-order-logic/g-del-s-completeness-theorem/consistent.md)
- [Recognizability by multi-stack machines](../../../../../../TheoryOfComputation/computability/decidable-and-recognizable-predicates/tm2-recognizable.md)
- [Effectively inseparable sets](../../../../../propositional-logic/intuitionistic-many-valued-and-substructural-logics/undecidable-substructural-calculi/commutative-action-logic/effectively-inseparable-sets.md)

## Proof depends on

None.

## Sources

- A. Visser, "Essential hereditary undecidability", *Archive for Mathematical Logic* 63(5–6):529–562, 2024, <https://doi.org/10.1007/s00153-024-00911-y>; read in the publisher's open-access PDF, with its page numbers: Section 2.1, p. 530, and Section 2.4, Theorems 9 and 10, p. 538.
- M. Boykan Pour-El, "Effectively extensible theories", *The Journal of Symbolic Logic* 33(1):56–68, 1968 (not read; unverified); cited through Visser (2024), Section 2.4, p. 538.
- M. Boykan Pour-El and S. Kripke, "Deduction-preserving 'Recursive Isomorphisms' between theories", *Fundamenta Mathematicae* 61:141–163, 1967, Theorem 2 (not read; unverified); cited through Visser (2024), Section 2.4, p. 538.
