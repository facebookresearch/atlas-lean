# Multiplication matrices and discriminants after localization

Let $S$ be a commutative algebra over a commutative ring $R$, and let $b$ be a finite basis of $S$ over $R$. Localize $R$ at a multiplicative set $U$ and $S$ at the image of $U$. The discriminant of the induced basis over $R_U$ is the image in $R_U$ of the discriminant of $b$. This compares the discriminant elements for those bases, not only the ideals they generate.

## Idea

The trace pairing on the basis gives a matrix. Its entries localize along the base map, and taking a determinant commutes with that map. Reflecting equality back from the localized ring is a different matter: it can fail when a denominator kills a nonzero element.

## Statements

- [Localizing the discriminant of a specified basis](discriminant.md)
- [Localizing the matrix of multiplication by an algebra element](multiplication-matrix.md) — computes the localized matrix of the multiplication operator in the induced basis.
- [Localizing the trace matrix of a basis](trace-matrix.md) — identifies the entries whose determinant gives the discriminant.
- [Testing a norm equality after inverting non-zero-divisors](testing-a-norm.md) — contrasts forward compatibility with reflection of a norm equality when the denominators are regular.

## Background

- [The norm commutes with base change](../norm-base-change.md)
- [The trace commutes with base change](../trace-base-change.md)
- [Discriminants under a change of basis](../../discriminant-change-of-basis.md)
- [The discriminant commutes with localization](../../../ramification/different-and-discriminant-ideals/map-discriminant-ideal-eq-localization-o.md)
- [Localization of the extension discriminant](../../../../NumberTheory/algebraic-number-theory/discriminants-ramification/discriminants-of-number-fields/extension-discriminant-localization.md)

## Sources

- J. S. Milne, [*Algebraic Number Theory*](https://www.jmilne.org/math/CourseNotes/ANT.pdf), v3.08 (19 July 2020), Chapter 2, p. 31, and p. 33 (before Lemma 2.23), for the matrix interpretations before localization. Each localization result is credited on its own page.
- Mathlib, [the matrix of the trace pairing](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RingTheory/Trace/Basic.lean#L338 "Algebra.traceMatrix").
