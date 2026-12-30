# Rational answers to Robertson–Webb queries

Let $V$ be a valuation on the cake $[0,1]$ with density

$$
\rho(t)=\sum_{j=1}^m h_j\,\mathbf{1}_{(a_j,b_j]}(t),
\qquad \int_0^1 \rho(t)\,dt=1.
$$

Here $m$ is a positive integer, the endpoints $a_j,b_j$ and heights $h_j$ are rational,
and $h_j \ge 0$. Each indicator is one on its interval and zero elsewhere.
Intervals may overlap, and an interval with $b_j \le a_j$ is empty.
The value of a piece is the integral of $\rho$ over it with respect to length.

Both of the following query responses are rational and can be computed exactly using finitely many rational arithmetic operations and comparisons:

- For rational $x,y \in [0,1]$, the evaluation $V([x,y])$, with value zero if $y < x$.
- For rational $x \in [0,1]$ and rational $0 \le \alpha \le V([x,1])$, the least $c \in [x,1]$ with $V([x,c])=\alpha$.
  For target zero the response is $x$. If the target is attained on an interval of endpoints, the response is the left endpoint of the full interval of solutions in $[x,1]$.

## Depends on

- [RWValuation](rwvaluation.md)
- [Piecewise Constant Density](piecewise-constant-density.md)
- [Density](density.md)
- [Measure](measure.md)
- [To RWValuation](to-rwvaluation.md)
- [Eval](eval.md)
- [Cut](cut.md)

## Proof depends on

- [Measure Real Icc](measure-real-icc.md)
- [The measure restricted to a subset](../../../MeasureTheory/measures/measures-and-countable-additivity/restriction-of-a-measure-to-a-set/the-measure-restricted-to-a-subset.md)
- [Integrating a countable sum of nonnegative functions](../../../MeasureTheory/integration/nonnegative-lebesgue-integral/lebesgue-integral/nonnegative-series.md)
- [Integral of a constant on a set](../../../MeasureTheory/integration/nonnegative-lebesgue-integral/lebesgue-integral/lintegral-indicator-const.md)
- [Lebesgue measure of a half-open interval](../../../MeasureTheory/lebesgue-measure/lebesgue-measure-on-euclidean-spaces/lebesgue-measure-on-the-real-line/lebesgue-measure-of-a-half-open-interval.md)
- [Least cut point for a piecewise constant density](exists-unique-is-least-cut-2.md)
- [Cut spec](cut-spec.md)
- [Eval self](eval-self.md)
- [Eval mono right](eval-mono-right.md)
- [Additivity of evaluation queries](eval-add-eval.md)
- [The greatest member of a finite set strictly below a point](../../../SetTheory/finite-sets/bounds-and-extrema-of-finite-sets/greatest-member-strictly-below-a-point.md)

## Expansion

- Exact evaluation for rational weighted intervals.
- Rationality and exact computation of the least cut point, including ties on intervals of zero density.

## Sources

The rationality and exact computation results are derived here. The valuation and query conventions are those of `MathlibExt.GameTheory.FairDivision.RobertsonWebb` (`RWValuation.eval`, `RWValuation.cut`, `PiecewiseConstantDensity.density` and `PiecewiseConstantDensity.toRWValuation`).
