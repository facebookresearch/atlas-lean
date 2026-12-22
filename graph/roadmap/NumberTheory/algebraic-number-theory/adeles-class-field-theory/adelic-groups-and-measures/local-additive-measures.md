# Normalization of the local additive Haar measures

Let $K$ be a number field. On the additive group of each completion $K_v$, use the regular
Borel Haar measure $dx_v$ specified as follows:

- At a real place use Lebesgue measure.
- At a complex place use twice planar Lebesgue measure, in real and imaginary coordinates.
- At a finite place over $p$ let $\mathcal O_v$ be the valuation ring and $\mathfrak d_v$
  its different over $\mathbb Z_p$. Normalize by
  $\operatorname{vol}(\mathcal O_v)=N(\mathfrak d_v)^{-1/2}$, where
  $N(\mathfrak d_v)=\#(\mathcal O_v/\mathfrak d_v)$.

## Depends on

- [Adelic norm](../adeles-and-ideles/adelic-norm.md), for the places and completions.
- [Haar measure](../../../../MeasureTheory/haar-measure/is-haar-measure.md), on the additive group.
- [Differents of completions](../../../../RingTheory/ramification/different-and-discriminant-ideals/differents-of-completions.md), for the local different and its norm.

## Proof depends on

- [Compactness of the local integers](../adeles-and-ideles/is-compact-adic-completion-integers.md), for the compact open set at a finite place.
- [Existence of Haar measure](../../../../MeasureTheory/haar-measure/existence-and-uniqueness-of-haar-measure/is-haar-measure-haar-measure.md), before rescaling.
- [Uniqueness up to scale](../../../../MeasureTheory/haar-measure/existence-and-uniqueness-of-haar-measure/is-mul-left-invariant-eq-smul-of-regular.md), for uniqueness with the specified normalization.

## Sources

- B. Poonen, *Tate's thesis*, MIT 18.786, Spring 2015, PDF of 2025-10-11, Proposition 4.8, p. 16 (not read; unverified).
