# Two limits for Galton–Watson generation sizes on survival

Let $Z_n$ be the size of generation $n$ of a Galton–Watson tree started from one
root, with offspring law $\nu$ on $\mathbb N=\{0,1,\ldots\}$ and mean
$1 < m < \infty$. Write $S=\{Z_n>0\text{ for every }n\ge0\}$ for survival
and $q$ for the extinction probability. Suppose the positive deterministic
constants $c_n$ satisfy the three Seneta–Heyde conditions. Thus $Z_n/c_n$
converges almost surely to a finite nonnegative random variable $U$,
$\mathbb P(U=0)=q$, and $c_{n+1}/c_n\to m$. Set

$$
H=\sum_{k\ge1} k\log k\,\nu(\{k\})\in[0,\infty],
$$

where $\log$ is the natural logarithm. Then $\mathbb P(S)=1-q>0$, and there is a finite
nonnegative random variable $V$ such that, almost surely on $S$,

$$
\frac{Z_n}{c_n}\longrightarrow U\in(0,\infty),\qquad
\frac{Z_n}{m^n}\longrightarrow V\in[0,\infty).
$$

If $H < \infty$, then $V>0$ almost surely on $S$. If $H=\infty$, then
$V=0$ and $Z_n/m^n\to0$ almost surely on the whole probability space,
including on $S$.

## Depends on

- [Labelled Galton–Watson trees and projection to generation counts](../galton-watson-process/ulam-harris-labelled-galton-watson-trees-and-pro.md)
- [Mean offspring number](../galton-watson-process/mean.md)
- [Extinction probability of a Galton–Watson process](../galton-watson-process/extinction-prob.md)
- [The Seneta–Heyde theorem](seneta-heyde-theorem.md)
- [Probability measure](../../foundations/probability-measures/is-probability-measure.md)
- [Measurable function](../../../MeasureTheory/measurable-spaces/measurable-spaces-and-measurable-functions/measurable-functions/measurable.md)
- [Almost everywhere](../../../MeasureTheory/measures/measures-and-countable-additivity/measures/ae.md)
- [Convergence to a real limit](../../../Analysis/sequences-and-series/limits-of-real-sequences/limit.md)
- [Real logarithm](../../../Analysis/special-functions/elementary-transcendental-functions/exponentials-logarithms-and-powers/real-logarithm/log.md)

## Proof depends on

- [Galton–Watson extinction criterion](../galton-watson-process/extinction-prob-eq-one-iff.md)
- [Normalized Galton–Watson martingale](../galton-watson-process/galton-watson-martingale/normalized-galton-watson-martingale.md)
- [The Kesten–Stigum theorem](../galton-watson-process/kesten-stigum-l-log-l-criterion.md)
- [Expected value of a random variable](../../foundations/laws-of-random-variables-and-identical-distribut/expectation/expectation-random-variable.md)
- [An order-preserving bijection including the endpoints](../../../Analysis/special-functions/elementary-transcendental-functions/exponentials-logarithms-and-powers/extended-logarithm-as-an-order-isomorphism/an-order-preserving-bijection-including-the-endp.md)
- [Power series of the exponential function](../../../Analysis/special-functions/elementary-transcendental-functions/exponentials-logarithms-and-powers/real-exponential-power-series.md)
- [Measurability of a constant indicator](../../../MeasureTheory/measurable-spaces/measurable-spaces-and-measurable-functions/measurable-functions/constant-indicator.md)
- [Integrating a countable sum of nonnegative functions](../../../MeasureTheory/integration/nonnegative-lebesgue-integral/lebesgue-integral/nonnegative-series.md)
- [Integral of a constant on a set](../../../MeasureTheory/integration/nonnegative-lebesgue-integral/lebesgue-integral/lintegral-indicator-const.md)
- [Monotonicity of a measure](../../../MeasureTheory/measures/measures-and-countable-additivity/measures/measure-mono.md)
- [Removing a subset of finite measure](../../../MeasureTheory/measures/measures-and-countable-additivity/measures/finite-measure-difference.md)
- [Intersecting a set with one that contains almost all of it](../../../MeasureTheory/measures/measures-and-countable-additivity/measures/intersection-with-a-relatively-conull-set.md)
- [Countable subadditivity of a measure](../../../MeasureTheory/measures/measures-and-countable-additivity/measures/measure-i-union-le.md)
- [Uniqueness of a Hausdorff limit](../../../Analysis/sequences-and-series/limits-of-real-sequences/unique-limit.md)

## Expansion

It remains to check the identification of $H$ with the logarithmic offspring
moment in the Kesten–Stigum theorem, including the zero offspring term.
Check that survival has positive probability and that the zero sets of the
limits agree with extinction up to null sets when $H < \infty$. Verify the
common almost-sure assertions in both cases, including when $q=0$.

## Sources

This result is derived here. The references below concern the conventions for
normalizing Galton–Watson generation sizes.

- K. B. Athreya and P. E. Ney, *Branching Processes*, Springer (1972), Chapter I, Section 10, <https://doi.org/10.1007/978-3-642-65371-1> (not read; unverified).
- C. C. Heyde, "Extension of a result of Seneta for the super-critical Galton–Watson process", Annals of Mathematical Statistics 41 (1970), 739–742, <https://doi.org/10.1214/aoms/1177697127> (not read; unverified).
