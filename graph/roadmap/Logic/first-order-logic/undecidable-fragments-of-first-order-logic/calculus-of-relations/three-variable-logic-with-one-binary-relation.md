# Three-variable logic with one binary relation is undecidable

Validity of first-order formulas with at most three variables over a signature consisting of a single binary relation symbol, without equality, is undecidable; so is validity over finite structures.

**Theorem (Nakamura).** Let $a$ be a binary relation symbol, and let $\mathrm{FO}^3_{\{a\}}$ be the set of first-order formulas built from atoms $a(x, y)$ (with variables $x, y$, possibly equal) by $\vee$, $\neg$ and $\exists$, containing at most three distinct variables, free or bound, with no equality symbol, no constants and no function symbols; variables may be requantified. A formula is *valid* (*finitely valid*) if it holds under every assignment in every structure (every finite structure) $(|M|, R)$ with $|M| \neq \emptyset$ and $R \subseteq |M|^2$. The validity problem and the finite validity problem for $\mathrm{FO}^3_{\{a\}}$ are both undecidable.

This is the least undecidable case along both of its restrictions: monadic first-order logic (Löwenheim) and two-variable first-order logic, even with equality (Mortimer; Grädel, Kolaitis and Vardi), are decidable.

## Depends on

- [Decidability by multi-stack machines](../../../../TheoryOfComputation/computability/decidable-and-recognizable-predicates/tm2-decidable.md)

## Proof depends on

- [The calculus of relations with one character is undecidable](calculus-of-relations-with-one-character.md)
- [Calculus of relations](calculus-of-relations.md)
- [Translating relation terms into three-variable logic](relation-terms-in-three-variable-logic.md)
- [One-character relation equations reduce to equality-free three-variable validity](relation-equations-to-three-variable-validity.md)

## Expansion

The [term translation](relation-terms-in-three-variable-logic.md) uses the third variable as the witness for relational composition and introduces equality only at the identity constant. The [equation reduction](relation-equations-to-three-variable-validity.md) then universally quantifies the two endpoints of a biconditional, preserving truth in each structure and therefore both kinds of validity. The remaining input is the [one-character equation undecidability result](calculus-of-relations-with-one-character.md) for composition, union, and complement, in both the unrestricted and finite cases (Nakamura, Theorem 17).

## Sources

- Y. Nakamura, "The Undecidability of FO3 and the Calculus of Relations with Just One Binary Relation", in *Logic and Its Applications (ICLA 2019)*, Lecture Notes in Computer Science 11600, Springer, 2019, pp. 108–120, <https://doi.org/10.1007/978-3-662-58771-3_11>; numbers from the corrected long version arXiv:2610.35770v1, <https://arxiv.org/abs/2610.35770v1>: Section 2 (the logics $\mathrm{FO}^k_A$ and validity), Lemma 3, Theorem 18 and Section 1 (the decidable monadic and two-variable cases).
