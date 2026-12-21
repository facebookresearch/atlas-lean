# Multiplicity of divisors

The exponent of an integer prime in a factorization has an analogue even when complete factorizations are unavailable: test the successive powers of one divisor. The extended value also records when this test never stops.

## Divisibility by powers

- [Extended multiplicity of an element in a monoid](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RingTheory/Multiplicity.lean#L44 "emultiplicity")
- [A power divides exactly up to the extended multiplicity](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RingTheory/Multiplicity.lean#L272 "pow_dvd_iff_le_emultiplicity")
- [Removing a maximal divisor power leaves a nondivisible factor](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RingTheory/Multiplicity.lean#L363 "FiniteMultiplicity.exists_eq_pow_mul_and_not_dvd")
- [Every element has infinite extended multiplicity in zero](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RingTheory/Multiplicity.lean#L550 "emultiplicity_zero_right")

## Arithmetic of the exponent

- [Extended multiplicity of a prime in a product](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RingTheory/Multiplicity.lean#L762 "emultiplicity_mul")
- [Extended multiplicity of a prime in a power](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RingTheory/Multiplicity.lean#L781 "emultiplicity_pow")
- [A lower bound for the multiplicity of a sum](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RingTheory/Multiplicity.lean#L585 "min_le_emultiplicity_add")
- [Unequal extended multiplicities give the exact value on a sum](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RingTheory/Multiplicity.lean#L658 "emultiplicity_add_eq_min")

## Related articles

- [Prime elements in a commutative monoid with zero](../../../Algebra/divisibility-and-gcd/prime-elements.md)
- [The p-adic valuation of a product of nonzero integers is the sum of their p-adic valuations](../../../NumberTheory/p-adic-numbers/p-adic-valuations-norms-and-completion/p-adic-order-integer-additive.md)

## Sources

- Victor Shoup, [*A Computational Introduction to Number Theory and Algebra*](https://shoup.net/ntb/ntb-v2.pdf), version 2 (2008), §1.3, pp. 10–11 and Exercise 1.29, p. 13.
- Ross Paterson, [*Introduction to the $p$-adic numbers*](https://ramifiedprime.github.io/Teaching/BristolpAdics/Notes.pdf), February 2024, §1.1, Definition 1.1 and Proposition 1.3, pp. 3–4.
