# Comparison of outer measures by small-ball derivatives

Let $\mu,\nu$ be positive Radon measures on $\mathbb R^n$, let $A\subseteq\mathbb R^n$ be arbitrary, and let $0<t<\infty$. Write $\mu^*(A)$ and $\nu^*(A)$ for the outer measures of $A$; no measurability of $A$ is required. For the ratios of $\nu$-mass to $\mu$-mass on centered closed balls:

- If the **lower** derivative satisfies $\underline D_\mu\nu(x)\le t$ at every $x\in A$, then $\nu^*(A)\le t\,\mu^*(A)$.
- If the **upper** derivative satisfies $\overline D_\mu\nu(x)\ge t$ at every $x\in A$, then $\nu^*(A)\ge t\,\mu^*(A)$.

Here the lower derivative is the limit inferior and the upper one the limit superior as the radius decreases to zero; both are $+\infty$ if a denominator ball has zero mass.

## Depends on

- [Upper and lower small-ball derivatives](upper-and-lower-small-ball-derivatives.md)
- [Regular measure](../../../measures/regular-measures/radon-measures/regular.md)

## Proof depends on

- [Measure of a set as an infimum over open supersets](../../../measures/regular-measures/outer-regularity-of-lebesgue-measure/measure-eq-i-inf-is-open.md): in the first implication choose an open superset of $A$ with nearly the same $\mu$-mass when $\mu^*(A)$ is finite.
- [Countable subadditivity of a measure](../../../measures/measures-and-countable-additivity/measures/measure-i-union-le.md): the uncovered $\nu$-null part contributes nothing to the upper estimate.
- [Measure](../../../measures/measures-and-countable-additivity/measures/measure.md): the disjoint closed balls in the selected cover have additive mass.
- [Disjoint closed-ball selection under a lower derivative bound](disjoint-closed-ball-selection-under-a-lower-derivative-bound.md): select balls satisfying the relaxed ratio bound and leaving a remainder of zero $\nu$-outer measure.

## Expansion


The disjoint closed-ball selection supplies the balls for the forward comparison, with the relaxed ratio bound and a remainder of zero $\nu$-outer measure. Supply the proof of the reverse comparison, which Kinnunen leaves as an exercise in Theorem 4.17(2) (p. 99).

## Sources

- Juha Kinnunen, *Real Analysis* (Aalto University, 2026), [§4.2, Definition 4.14, p. 97](https://math.aalto.fi/~jkkinnun/files/real_analysis.pdf#page=100), [Theorem 4.17(1)–(2), p. 98](https://math.aalto.fi/~jkkinnun/files/real_analysis.pdf#page=101), and [Remark 4.18 and the proof of (1), p. 99](https://math.aalto.fi/~jkkinnun/files/real_analysis.pdf#page=102); [§4.1, Theorem 4.12, p. 94](https://math.aalto.fi/~jkkinnun/files/real_analysis.pdf#page=97) is the covering input. The second comparison is stated in the theorem; its proof is not given.
- The pinned Mathlib [disjoint closed-ball covering theorem](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/MeasureTheory/Covering/Besicovitch.lean#L833-L838) supplies the countable disjoint selection leaving a null remainder for arbitrary sets. In the proof of the first comparison the uncovered part must be null for the numerator measure.
