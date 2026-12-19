# The unit jump on $(0,2)$ is not in $W^{1,1}$

Let $I=(0,2)$ with Lebesgue measure. Let $u:I\to\mathbb R$ equal zero on $(0,1]$ and one on $(1,2)$. Its $L^1(I)$ class does not belong to $W^{1,1}(I)$.

## Depends on

- [Sobolev class `W^{k,p}(U)`](../../../../Analysis/function-spaces/sobolev-classes-on-space-time-cylinders/mem-sobolev-on.md)
- [Weak partial derivative on an open set](../../../../Analysis/partial-differential-equations/elliptic-equations/weak-solutions-of-elliptic-equations/is-weak-partial-deriv-on.md)
- [The space $L^p$ of a measure](../../normed-and-ordered-structure-of-lp-spaces/lp-space-of-a-measure/lp.md)

## Proof depends on

- [Nikodym’s characterization by absolute continuity on coordinate lines](../../../real-functions/absolutely-continuous-functions/sobolev-functions-on-coordinate-lines/nikodym-characterization-on-coordinate-lines.md): use the forward implication in dimension one on a relatively compact open interval containing $1$.
- [Absolutely continuous function on an interval](../../../real-functions/absolutely-continuous-functions/absolute-continuity-on-an-interval/absolutely-continuous-on-interval.md): a representative on a compact subinterval around the jump must be continuous there.
- [Lebesgue measure of an open interval](../../../lebesgue-measure/lebesgue-measure-on-euclidean-spaces/lebesgue-measure-on-the-real-line/open-interval.md): every nonempty open subinterval on either side of the jump has positive measure.

## Sources

- Juha Kinnunen, *Sobolev Spaces*, Aalto University (PDF of 20 September 2026), [§2.3, Example 2.22, p. 44](https://math.aalto.fi/~jkkinnun/files/sobolev_spaces.pdf#page=47) for the step and the nonmembership assertion; [§2.6, Theorem 2.36, p. 55](https://math.aalto.fi/~jkkinnun/files/sobolev_spaces.pdf#page=58) and [forward proof, pp. 56–58](https://math.aalto.fi/~jkkinnun/files/sobolev_spaces.pdf#page=59) for the local absolutely continuous representative.
- Mathlib, [`AbsolutelyContinuousOnInterval.continuousOn`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/MeasureTheory/Function/AbsolutelyContinuous.lean#L260-L263) for continuity on the compact interval and [`MeasureTheory.Measure.eqOn_open_of_ae_eq`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/MeasureTheory/Measure/OpenPos.lean#L112-L125) for agreement with a constant throughout each open side from almost-everywhere agreement there.
