# Irreducible elements of the polynomial ring over a unique factorization domain

Let $A$ be a unique factorization domain with field of fractions $F$. An element of $A[X]$ is irreducible in $A[X]$ if and only if it is one of the following:

1. a constant polynomial $c$, where $c$ is an irreducible element of $A$;
2. a nonconstant [primitive polynomial](primitive-polynomial.md) $f \in A[X]$ that is irreducible in $F[X]$.

Here an element of an integral domain is irreducible if it is neither zero nor a unit and in every factorization of it as a product of two elements one of the factors is a unit.

## Depends on

- [Primitive polynomial over a unique factorization domain](primitive-polynomial.md)
- [Unit: an element with a two-sided inverse](../../../GroupTheory/semigroups-and-monoids/ring-unit.md)
- [Field](../../../Algebra/rings-and-fields/field.md)

## Proof depends on

- [Gauss's lemma: a factorization over the field of fractions gives one over the ring](gauss-lemma-factorization.md)
- [The content of a product is the product of the contents](content-is-multiplicative.md)

## Remarks

- Mathlib proves, over an integral domain $R$ with a gcd structure and its field of fractions $K$, that a primitive polynomial is irreducible in $R[X]$ exactly when its image is irreducible in $K[X]$ ([Polynomial.IsPrimitive.irreducible_iff_irreducible_map_fraction_map](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RingTheory/Polynomial/GaussLemma.lean#L257 "Polynomial.IsPrimitive.irreducible_iff_irreducible_map_fraction_map")).

## Sources

- J. S. Milne, *A Primer of Commutative Algebra*, version 4.03, 23 March 2020, https://www.jmilne.org/math/xnotes/CA.pdf, Section 4 (Unique factorization), Corollary 4.8, p. 17, deduced from Propositions 4.5 and 4.7; the definition of an irreducible element is at the start of Section 4, p. 14.
