# Calculus of relations

The calculus of relations, its one-character and positive variants, three-variable logic with one binary relation, and their undecidability.

- [Calculus of relations](calculus-of-relations.md)
- [The calculus of relations with one character is undecidable](calculus-of-relations-with-one-character.md)
- [Three-variable logic with one binary relation is undecidable](three-variable-logic-with-one-binary-relation.md)

## The positive calculus

Without difference, validity is decidable both for the positive calculus and for its extension by reflexive transitive closure (Nakamura, LICS 2023, Section I and Table I). For the language with both closure and difference, the upper bound uses finite countermodels and the lower bound uses periodic tilings (Nakamura, LICS 2023, Lemmas 21–22; RAMiCS 2024, abstract).

- [Positive and existential relation terms with closure](positive-and-existential-relation-terms.md)
- [The equational theory of the existential calculus with closure is in Π⁰₁](existential-equations-upper-bound.md)
- [Periodic domino tilings of the integer plane](periodic-domino-tilings.md)
- [The periodic domino problem on the integer plane is undecidable](periodic-domino-undecidability.md)
- [Eliminating an emptiness hypothesis from a relation inclusion](eliminating-an-emptiness-hypothesis.md)
- [Graph loops and the lower bound for positive equations with difference](graph-loops-and-equational-hardness.md)
- [Positive relation equations with closure and difference are Π⁰₁-complete](positive-equations-with-closure-and-difference.md)

## Sources

- Y. Nakamura, *Existential Calculi of Relations with Transitive Closure: Complexity and Edge Saturations*, LICS 2023, [arXiv:2304.12079v1](https://arxiv.org/abs/2304.12079v1), Section I and Table I (the decidable cases).
- Y. Nakamura, *Undecidability of the Positive Calculus of Relations with Transitive Closure and Difference: Hypothesis Elimination Using Graph Loops*, RAMiCS 2024, [conference abstract](https://easychair.org/smart-program/AiML2024/2024-08-21.html#talk:267172).
- For the more restrictive inclusion problem, see Y. Nakamura, *Undecidability of the Emptiness Problem of Deterministic Propositional While Programs with Graph Loop: Hypothesis Elimination Using Loops*, [arXiv:2504.20415v2](https://arxiv.org/abs/2504.20415v2), 2026 revision, Sections 2.1–2.2 and Corollary 8.2 (pp. 36–37). The preprint reports $\Pi^0_1$-completeness even for inclusions with only composition, union and graph loops on both sides, plus closure on the left and the difference constant on the right. A graph loop restricts a relation to its diagonal pairs. This stronger claim is from the revised preprint, not the conference abstract.
