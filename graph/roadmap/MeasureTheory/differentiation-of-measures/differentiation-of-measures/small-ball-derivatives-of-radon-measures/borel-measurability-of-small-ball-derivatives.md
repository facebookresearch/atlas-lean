# Borel measurability of small-ball derivatives

For positive Radon measures $\mu,\nu$ on $\mathbb R^n$, the lower and upper derivatives $\underline D_\mu\nu$ and $\overline D_\mu\nu$ are Borel measurable as functions to $[0,+\infty]$. They use centered closed balls, with both values set to $+\infty$ at a point where some denominator ball has zero mass. On the set where the two values coincide and are finite, the common derivative $D_\mu\nu$ is Borel measurable for the relative Borel structure.

## Depends on

- [Upper and lower small-ball derivatives](upper-and-lower-small-ball-derivatives.md)
- [Borel σ-algebra](../../../measurable-spaces/measurable-spaces-and-measurable-functions/sigma-algebras/borel.md)
- [Measurable function](../../../measurable-spaces/measurable-spaces-and-measurable-functions/measurable-functions/measurable.md)

## Proof depends on

- [Infima of sequences of measurable functions are measurable](../../../measurable-spaces/measurable-spaces-and-measurable-functions/measurable-functions/i-inf.md): countable extrema over positive rational radii preserve measurability.
- [Suprema of sequences of measurable functions are measurable](../../../measurable-spaces/measurable-spaces-and-measurable-functions/measurable-functions/i-sup.md): countable extrema over positive rational radii preserve measurability.
- [Measure of a set as an infimum over open supersets](../../../measures/regular-measures/outer-regularity-of-lebesgue-measure/measure-eq-i-inf-is-open.md): open supersets approximate the mass of each closed ball, giving upper semicontinuity as its center varies with the radius fixed.
- [Heine–Borel theorem: in a proper metric space, compact means closed and bounded](../../../../Topology/metric-spaces/heine-borel.md): each closed Euclidean ball is compact and has finite Radon mass.
- [Continuity of measures from below and from above](../../../measures/measures-and-countable-additivity/continuity-of-measures/measure-continuity.md): closed balls of radii decreasing to $r>0$ decrease to the closed ball of radius $r$; continuity from above gives right continuity of the ball masses in the radius.

## Expansion

Supply the countable rational-radius Borel argument for both envelopes and their finite coincidence locus in Lemma 4.16 (pp. 97–98), including the zero-denominator convention.

## Sources

- Juha Kinnunen, *Real Analysis* (Aalto University, 2026), [§4.2, Definition 4.14, p. 97](https://math.aalto.fi/~jkkinnun/files/real_analysis.pdf#page=100) and [Lemma 4.16 and proof, pp. 97–98](https://math.aalto.fi/~jkkinnun/files/real_analysis.pdf#page=100). Lemma 4.16 states all three measurability assertions. The proof on p. 98 establishes upper semicontinuity of the fixed-radius masses and the rational-radius argument for the upper derivative; the inference from upper semicontinuity to Borel measurability, and the analogous proofs for the lower and common derivatives, are posed as exercises in that proof.
- For the first exercise step, [upper semicontinuity implies Borel measurability](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/MeasureTheory/Constructions/BorelSpace/Order.lean#L712-L714) in pinned Mathlib; this is an input, not a formalization of Lemma 4.16.
