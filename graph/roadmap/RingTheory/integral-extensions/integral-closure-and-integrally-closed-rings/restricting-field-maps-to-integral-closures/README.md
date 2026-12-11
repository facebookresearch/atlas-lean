# Restricting field maps to integral closures

A map of extension fields that fixes the base sends integral elements to integral elements. Going in the opposite direction needs more: if the base field is the fraction field of the base domain and the source extension is algebraic, every source element has a presentation with an integral numerator and a nonzero denominator from the base domain. This lets a map of integral closures determine a field map on the whole source. The construction works for algebraic extensions of infinite degree as well as finite ones.

## Restricting a map

- [Restriction of a field map to integral elements](restricting-a-field-map.md)
- [Restriction to integral closures respects composition](composition-of-restrictions.md)

## Extending across the base denominators

- [Lifting an algebra map by clearing base denominators](lifting-from-the-integral-closure.md)
- [Lifting the restriction recovers the field map](lifting-a-restricted-map.md)
- [Restricting the lift recovers the integral-closure map](restricting-a-lifted-map.md)

## Endomorphisms and automorphisms

- [Field and integral-closure endomorphisms under composition](endomorphism-monoids.md)
- [Field automorphisms and automorphisms of the integral closure](automorphism-groups.md)

## Related results

- [The elements integral over a commutative ring form a subalgebra](../../algebraic-integers-ring.md)
- [Fraction field of the integral closure in an algebraic extension](https://github.com/facebookresearch/atlas-lean/blob/dd254c0d3607bb3cfe60f85d9a602c6a5ae8920f/graph/roadmap/RingTheory/integral-extensions/integral-closure-and-integrally-closed-rings/fraction-field-of-the-integral-closure.md)

## Sources

- J. S. Milne, [*A Primer of Commutative Algebra*](https://www.jmilne.org/math/xnotes/CA.pdf), v4.03 (23 March 2020), Proposition 5.1 and its proof, pp. 18–19; Proposition 6.7 and Corollary 6.8 with proof, p. 27; proof of Proposition 6.11, p. 28, for the monic-equation calculation in its stated finite-extension case.
