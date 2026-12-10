# The number of variables of a Noether normalization is the dimension

Let $K$ be a field, let $R$ be a finitely generated $K$-algebra, and let $K[z_1, \dots, z_n] \to R$ be an injective homomorphism of $K$-algebras from a polynomial ring in $n$ variables over $K$ that makes $R$ a finitely generated module over $K[z_1, \dots, z_n]$. Then $n = \dim R$, the Krull dimension of $R$. In particular, every finitely generated algebra over a field has finite Krull dimension.

## Depends on

- [Krull dimension of a commutative semiring](krull-dimension.md)
- [Field](../../../Algebra/rings-and-fields/field.md)
- [Finitely generated algebra](../../algebras-and-differentials/finitely-generated-algebra.md)
- [Noether normalization for nonzero finite-type commutative algebras over a field](../../integral-extensions/noether-normalization.md)

## Proof depends on

- [Injective integral maps preserve Krull dimension](ring-krull-dim-eq-of-integral-of-injecti.md)
- [A polynomial ring in n variables over a field has dimension n](dimension-of-polynomial-ring-over-field.md)

## Remarks

- When $R$ is moreover a domain, its dimension is also the transcendence degree over $K$ of its fraction field: [Krull dimension equals transcendence degree](../units-residues-dimension-and-depth-of-local-ring/ring-krull-dim-eq-to-enat-trdeg-of-finit.md).

## Sources

- Andreas Gathmann, *Commutative Algebra*, class notes, TU Kaiserslautern, 2013/14, https://agag-gathmann.math.rptu.de/class/commalg-2013/commalg-2013.pdf, Chapter 11 (Dimension), Remark 11.10 (Noether normalization and dimension), using Lemma 11.8 and Proposition 11.9, with Chapter 10, Proposition 10.5 (Noether Normalization) for the setting.
