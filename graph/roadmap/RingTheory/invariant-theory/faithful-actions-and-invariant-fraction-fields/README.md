# Faithful actions on rings and their fraction fields

For a group acting by ring automorphisms, specifying the fixed base describes the image of the scalars, not necessarily an embedded copy of the scalar ring. Over domains one can ask the same question after passing to fraction fields. Integrality gives a route up; to recover the fixed ring on the way down the base is assumed integrally closed.

## Identifying the fixed base

- [Faithful action with the prescribed fixed base](fixed-base-action.md)
- [Identifying a faithfully acting scalar semiring with the fixed elements](fixed-subsemiring-isomorphism.md)
- [Passing the fixed-base condition to a quotient of the scalars](surjective-base-change.md)
- [A finite faithful action on a domain gives all automorphisms over the fixed base](all-algebra-automorphisms.md)

## Comparing rings and fraction fields

- [Passing a faithful action to fraction fields using integrality](integral-ascent.md)
- [The fixed field of fractions for a finite faithful action](finite-ascent.md)
- [Recovering the fixed ring from an integral extension and its fraction fields](integrally-closed-descent.md)
- [A fraction-field criterion for a finite faithful action with prescribed fixed ring](fraction-field-criterion.md)

## Related results

- [The fixed subring of a group action](https://github.com/facebookresearch/atlas-lean/blob/8a08c837ac28a88b42495d51418435fef368aec6/graph/roadmap/RingTheory/invariant-theory/invariants-of-finite-groups/fixed-subring.md)
- [A ring is integral over the fixed subring of a finite group](https://github.com/facebookresearch/atlas-lean/blob/8a08c837ac28a88b42495d51418435fef368aec6/graph/roadmap/RingTheory/invariant-theory/invariants-of-finite-groups/integral-over-invariants.md)
- [Fixed elements commute with localization](../../not-yet-classified/invariant-localization/is-localization-of-mem-range-iff.md)

## Sources

- J. S. Milne, [*Fields and Galois Theory*](https://www.jmilne.org/math/CourseNotes/FT.pdf), v5.10 (September 2022), Corollary 3.11, p. 38.
- The Stacks Project, revision `58aa52616ac4dd2abbe09658e4f090f126371076`, [Tag 03B7](https://stacks.math.columbia.edu/tag/03B7), the example of the simultaneous sign change on a polynomial ring in infinitely many variables: the fraction field of its invariant ring is the invariant field. This is an example, not the general assertion.
- The Stacks Project, revision `58aa52616ac4dd2abbe09658e4f090f126371076`, [Tag 09EA](https://stacks.math.columbia.edu/tag/09EA), proof of the lemma, for recovery of the fixed ring when the base is a discrete valuation ring and the upper ring is its integral closure in a finite Galois extension.
