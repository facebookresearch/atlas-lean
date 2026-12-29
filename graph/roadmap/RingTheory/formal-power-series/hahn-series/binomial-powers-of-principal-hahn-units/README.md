# Binomial powers of principal Hahn units

Let $R$ be a commutative binomial ring and let $G$ be a linearly ordered additive commutative monoid whose order is preserved and reflected by translation. For a Hahn unit $x$ over $R$ with $x-1$ of positive order and an exponent $s\in R$, its binomial power $x^s$ is the principal unit with underlying Hahn series

$$\sum_{n\geq 0}\binom{s}{n}(x-1)^n.$$

Order here is the least support exponent, with order $+\infty$ for zero. The sum is formal.

## Idea

Positive order makes the family of terms summable coefficient by coefficient. The term at index zero supplies the unit term; the remaining part has positive order. This gives a power within the subgroup of principal units rather than an exponentiation rule for arbitrary Hahn series.

## Statements

- [Raising a principal Hahn unit to a binomial-ring exponent](raising-a-principal-unit.md)
- [The formal binomial family of a Hahn series](binomial-family.md) — constructs the summable family and distinguishes its convention outside the positive-order case.
- [Positive-index terms of the binomial family have positive order](positive-order-terms.md) — checks the terms with positive index.
- [The binomial sum is again one plus a positive-order series](sum-near-one.md) — shows that the sum represents a unit in the required subgroup.
- [Adding exponents multiplies powers of a principal Hahn unit](adding-exponents.md) — describes multiplication of two powers of the same unit.
- [A coefficient of a binomial power at a multiple of a positive exponent](coefficient-at-a-multiple.md) — evaluates selected coefficients for a perturbation with a single monomial.

## Background

- [The binomial coefficient operation on a binomial structure](../../../ideals-and-constructions/witt-vectors-delta-rings-and-prisms/witt-vectors/binomial-rings-and-integer-valued-polynomials/binomial-coefficient-operation.md)

## Sources

- G. A. Edgar, [*Transseries for Beginners*](https://people.math.osu.edu/edgar.2/preprints/trans_begin/beginners.pdf), author’s preprint, Definition 3.87, p. 30, for the real exponent on a small transseries perturbation of one, not the general binomial-ring construction.
- Mathlib, revision `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`: [summable binomial families](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RingTheory/HahnSeries/Binomial.lean#L29-L92) and [powers and the monomial coefficient](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RingTheory/HahnSeries/Binomial.lean#L98-L123).
