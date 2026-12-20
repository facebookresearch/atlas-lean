# In a finitely generated domain over a field every maximal chain of primes has length the dimension

Let $K$ be a field and let $R$ be a finitely generated $K$-algebra that is an integral domain. Then every maximal chain of prime ideals of $R$ has length $\dim R$, the Krull dimension of $R$; a chain $\mathfrak p_0 \subsetneq \cdots \subsetneq \mathfrak p_m$ of prime ideals is maximal when no prime ideal can be added to it to form a longer chain.

## Depends on

- [Krull dimension of a commutative semiring](krull-dimension.md)
- [Field](../../../Algebra/rings-and-fields/field.md)
- [Domain: a nontrivial ring in which nonzero elements can be cancelled](../../../Algebra/rings-and-fields/domain.md)
- [Finitely generated algebra](../../algebras-and-differentials/generators-and-presentations-of-algebras/finitely-generated-algebra.md)

## Proof depends on

- [A polynomial ring in n variables over a field has dimension n](dimension-of-polynomial-ring-over-field.md)
- [Quotients and local dimensions when maximal prime chains have uniform length](equicodimensional-rings-and-prime-ideals.md)

## Remarks

- Altman and Kleiman prove this through Noether normalization, in the form that a chain of prime ideals of $R$ has length at most the transcendence degree $d$ over $K$ of the fraction field of $R$, with equality exactly for maximal chains: Lemma (15.9). Their Theorem (15.13) identifies this $d$ with $\dim R$. For the formulation using the algebra itself, see [Krull dimension equals transcendence degree](../units-residues-dimension-and-depth-of-local-ring/ring-krull-dim-eq-to-enat-trdeg-of-finit.md).

## Sources

- Andreas Gathmann, *Commutative Algebra*, class notes, TU Kaiserslautern, 2013/14, https://agag-gathmann.math.rptu.de/class/commalg-2013/commalg-2013.pdf, Chapter 11 (Dimension), Corollary 11.12 and its proof.
- Allen Altman and Steven Kleiman, *A Term of Commutative Algebra*, version of September 1, 2013, author-hosted at https://web.mit.edu/18.705/www/13Ed.pdf, Section 15 (Noether Normalization), Lemma (15.9), p. 91, and Theorem (15.13), p. 92.
