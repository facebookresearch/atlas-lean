# Exact evaluation queries for a rational piecewise-constant density

Let $V$ be the valuation on the cake $[0,1]$ with density

$$
\rho(t)=\sum_{j=1}^m h_j\,\mathbf{1}_{(a_j,b_j]}(t),
\qquad \int_0^1 \rho(t)\,dt=1,
$$

where $m$ is a positive integer, the endpoints $a_j,b_j$ and the heights $h_j\ge0$ are rational, intervals may overlap, and an interval with $b_j\le a_j$ is empty. The value of a piece of the cake is the integral of $\rho$ over it with respect to length. Then for rational $x\le y$ in $[0,1]$,

$$
V([x,y])=\sum_{j=1}^m h_j\max\bigl(0,\ \min(b_j,y)-\max(a_j,x)\bigr),
$$

and $V([x,y])=0$ if $y<x$. So the evaluation response is rational and is computed exactly with finitely many rational additions, subtractions, multiplications and comparisons.

## Depends on

- [RWValuation](rwvaluation.md)
- [Piecewise Constant Density](piecewise-constant-density.md)
- [Density](density.md)
- [Measure](measure.md)
- [To RWValuation](to-rwvaluation.md)
- [Eval](eval.md)

## Proof depends on

- [Measure Real Icc](measure-real-icc.md)
- [The measure restricted to a subset](../../../MeasureTheory/measures/measures-and-countable-additivity/restriction-of-a-measure-to-a-set/the-measure-restricted-to-a-subset.md)
- [Integrating a countable sum of nonnegative functions](../../../MeasureTheory/integration/nonnegative-lebesgue-integral/lebesgue-integral/nonnegative-series.md)
- [Integral of a constant on a set](../../../MeasureTheory/integration/nonnegative-lebesgue-integral/lebesgue-integral/lintegral-indicator-const.md)
- [Lebesgue measure of a half-open interval](../../../MeasureTheory/lebesgue-measure/lebesgue-measure-on-euclidean-spaces/lebesgue-measure-on-the-real-line/lebesgue-measure-of-a-half-open-interval.md)

## Expansion

Compare the query conventions, in particular the normalization of the valuation and the value of an interval, with the chapter by Procaccia cited below. The formula is derived here for the conventions of this page and is not credited to the cited works; its proof needs no further pages.

## Sources

- A. D. Procaccia, *Cake Cutting Algorithms*, Chapter 13 of F. Brandt, V. Conitzer, U. Endriss, J. Lang and A. D. Procaccia (eds.), *Handbook of Computational Social Choice*, Cambridge University Press, 2016, §§13.2 and 13.4 (not read; unverified): background, for the cake, the valuations and the evaluation and cut queries of the Robertson–Webb model.
- J. Robertson and W. Webb, *Cake-Cutting Algorithms: Be Fair If You Can*, A K Peters, 1998 (not read; unverified): background, for the model named after its authors.
- The formula and its proof are derived here. The valuation and query conventions are those of `MathlibExt.GameTheory.FairDivision.RobertsonWebb` (`RWValuation.eval`, `PiecewiseConstantDensity.density` and `PiecewiseConstantDensity.toRWValuation`).
