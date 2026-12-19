# Finite indices of ideal products and powers

Let $I$ be a finitely generated ideal of a commutative ring $R$ with identity. If $R/I$ has finitely many elements, then so does $R/I^n$ for every nonnegative integer $n$. Here the powers are ordinary products of ideals; at $n=0$ the ideal is $R$ and the quotient has one element. The ring need not be Noetherian.

## Idea

Going from $I^n$ to $I^{n+1}$ introduces one more layer of residue classes. A finite generating set for $I$ gives finitely many products generating $I^n$, and the layer $I^n/I^{n+1}$ is spanned by their images over the finite ring $R/I$. This explains why finiteness survives each step, without implying an exact formula for the index.

## Statements

- [All powers of a finitely generated finite-index ideal have finite quotient](finite-quotients-by-all-powers.md)
- [Multiplying a finite-index submodule by an ideal](finite-index-after-ideal-multiplication.md) — gives the module form of the finite-layer argument.
- [A generator bound for the index of an ideal times a submodule](a-generator-bound-for-the-index.md) — bounds the growth of the additive index in terms of a chosen generating set.
- [A product of finitely generated finite-index ideals has finite quotient](finite-quotient-by-a-product.md) — allows different finite-index ideals as factors instead of repeated copies of one ideal.
- [Bounding the number of residue classes modulo an ideal power](a-bound-for-the-size-of-a-power-quotient.md) — turns the successive generator bounds into a bound for the whole quotient.

## Background

- [Finitely generated module](../../../modules/finitely-generated-module.md)
- [Quotient ring of a commutative ring by an ideal](../../quotient-ring.md)

## Sources

- J. S. Milne, [*Algebraic Number Theory*](https://www.jmilne.org/math/CourseNotes/ANT.pdf), v3.08 (19 July 2020), Chapter 1, p. 22, formulas (3)–(4), for the module quotient used in the finiteness argument.
- A. Altman and S. Kleiman, [*A Term of Commutative Algebra*](https://web.mit.edu/18.705/www/13Ed.pdf), 1 September 2013, (20.11), p. 118, for the ideal-power filtration. Example (20.4), p. 117, describes homogeneous monomial bases in the polynomial-ring setting.
