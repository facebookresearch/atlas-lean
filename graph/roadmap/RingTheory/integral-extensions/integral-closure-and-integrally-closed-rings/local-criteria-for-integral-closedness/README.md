# Local criteria for integral closedness

A localization may contain fractions missing from the original ring. For a selected family the intersection condition says that no fraction outside the ring survives in every member. At maximal ideals the local test needs no separate intersection assumption. All of these criteria concern ordinary integral closedness in a fraction field.

## Intersection inside a fraction field

- [Intersections of integrally closed intermediate rings](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RingTheory/LocalProperties/IntegrallyClosed.lean#L31 "IsIntegrallyClosed.iInf")
- [Recovering an integrally closed base from intermediate rings](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RingTheory/LocalProperties/IntegrallyClosed.lean#L42 "IsIntegrallyClosed.of_iInf_eq_bot")

## Families of localizations

- [Testing integral closedness with a family of denominator sets](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RingTheory/LocalProperties/IntegrallyClosed.lean#L48 "IsIntegrallyClosed.of_localization_submonoid")
- [Testing integral closedness at a selected set of primes](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RingTheory/LocalProperties/IntegrallyClosed.lean#L58 "IsIntegrallyClosed.of_localization")

## Maximal ideals

- [Integral closedness can be tested at the nonzero maximal ideals](nonzero-maximal-ideals.md)
- [Testing integral closedness with chosen models of the local rings](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RingTheory/LocalProperties/IntegrallyClosed.lean#L91 "IsIntegrallyClosed.of_isLocalization_maximal")

## Related results

- [Normality of a domain is a local property](../../krull-cohen-seidenberg-theory/normality-is-local.md)
- [Normal domain](../../krull-cohen-seidenberg-theory/normal-domain.md)
- [Integral closure commutes with localization](../../krull-cohen-seidenberg-theory/integral-closure-commutes-with-localization.md)

## Sources

- J. S. Milne, [*A Primer of Commutative Algebra*](https://www.jmilne.org/math/xnotes/CA.pdf), v4.03 (23 March 2020), Proposition 6.16, p. 29, for the equivalence between integral closedness of a domain and of all its prime or all its maximal localizations.
