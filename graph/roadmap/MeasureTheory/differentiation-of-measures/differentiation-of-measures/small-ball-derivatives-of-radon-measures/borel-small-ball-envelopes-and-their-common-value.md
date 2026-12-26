# Borel measurability of both ball derivatives and their finite common value

For positive Radon measures $\mu,\nu$ on $\mathbb R^n$, the lower and upper derivatives $\underline D_\mu\nu$ and $\overline D_\mu\nu$ are Borel measurable as functions to $[0,+\infty]$. They use centered closed balls, with both values set to $+\infty$ at a point where some denominator ball has zero mass. On the set where the two values coincide and are finite, the common derivative $D_\mu\nu$ is Borel measurable for the relative Borel structure.

## Depends on

- [Upper and lower small-ball derivatives](upper-and-lower-small-ball-derivatives.md)
- [Borel σ-algebra](../../../measurable-spaces/measurable-spaces-and-measurable-functions/sigma-algebras/borel.md)
- [Measurable function](../../../measurable-spaces/measurable-spaces-and-measurable-functions/measurable-functions/measurable.md)

## Proof depends on

- [Upper semicontinuity of closed-ball mass in the center](closed-ball-mass-as-a-function-of-the-center.md)
- [Upper semicontinuity implies measurability](upper-semicontinuity-implies-measurability.md)
- [Measurable diagonal of a second-countable Hausdorff space](diagonal-of-a-second-countable-hausdorff-space.md): apply this to $[0,+\infty]$ with its Borel $\sigma$-algebra.
- [Coincidence set of two measurable maps](measurable-coincidence-set.md): the zero-denominator sets and the equality of the two envelopes.
- [Measurability of multiplication on the extended nonnegative reals](multiplication-of-extended-nonnegative-numbers.md)
- [Measurability of inversion on the extended nonnegative reals](inversion-of-extended-nonnegative-numbers.md)
- [Joint measurability of division from multiplication and inversion](jointly-measurable-division.md)
- [Pointwise quotient of measurable maps](../../../measurable-spaces/measurable-spaces-and-measurable-functions/measurable-functions/quotient.md)
- [Pasting two measurable maps on a measurable set](measurable-piecewise-function.md): use $+\infty$ on each zero-denominator set, including where the numerator is zero. Ordinary division on $[0,+\infty]$ gives $0/0=0$ instead.
- [Right continuity of closed-ball mass in the radius](closed-ball-mass-as-a-function-of-the-radius.md)
- [Rational density in an Archimedean ordered field](../../../../SetTheory/number-systems/archimedean-property-of-the-real-line/rational-density.md): approximation from above within each radius interval.
- [Limit inferior along a filter basis](filter-basis-liminf.md)
- [Limit superior along a filter basis](filter-basis-limsup.md)
- [Infima of sequences of measurable functions are measurable](../../../measurable-spaces/measurable-spaces-and-measurable-functions/measurable-functions/i-inf.md)
- [Suprema of sequences of measurable functions are measurable](../../../measurable-spaces/measurable-spaces-and-measurable-functions/measurable-functions/i-sup.md)
- [Strict comparison of measurable maps](measurable-strict-comparison.md): finiteness of the common value.
- [Measurability of the inclusion of a subspace](measurable-subspace-inclusion.md)
- [Real values of an extended nonnegative measurable function](measurable-real-values-of-extended-nonnegative-functions.md)
- [Composition of measurable maps](../../../measurable-spaces/measurable-spaces-and-measurable-functions/measurable-functions/composition.md)

## Sources

- Mathlib, [`ENNReal.zero_div`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Basic/ENNReal/Inv.lean#L350-L350), for the ordinary quotient before pasting.
- Juha Kinnunen, *Real Analysis* (Aalto University, PDF of 2 April 2026), [§4.2, Definition 4.14, p. 97](https://math.aalto.fi/~jkkinnun/files/real_analysis.pdf#page=100) and [Lemma 4.16 and proof, pp. 97–98](https://math.aalto.fi/~jkkinnun/files/real_analysis.pdf#page=100). Lemma 4.16 states all three measurability assertions. The proof on p. 98 establishes upper semicontinuity of the fixed-radius masses and the rational-radius argument for the upper derivative; the inference from upper semicontinuity to Borel measurability, and the analogous proofs for the lower and common derivatives, are posed as exercises in that proof.
- For the first exercise step, [upper semicontinuity implies Borel measurability](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/MeasureTheory/Constructions/BorelSpace/Order.lean#L712-L714) in pinned Mathlib; this is an input, not a formalization of Lemma 4.16.
- Mathlib, [measurability of a limit inferior and limit superior along a countable basis of countable sets](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/MeasureTheory/Constructions/BorelSpace/Order.lean#L1042-L1097), for the rational-radius limits. The [Vitali family result](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/MeasureTheory/Covering/Differentiation.lean#L402-L412) concerns almost-everywhere measurability under absolute continuity and a measurable representative, not the pointwise Borel assertions here.
