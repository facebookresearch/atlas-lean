# Seneta–Heyde constants compared with the mean

Let $\nu$ be an offspring law on $\mathbb N=\{0,1,\ldots\}$ with mean
$1 < m < \infty$. Start the Galton–Watson process with one individual and
write $Z_n$ for the size of generation $n$ and $q$ for the extinction probability.
Let $c_0,c_1,\ldots$ be any positive deterministic real constants satisfying all
three properties of the Seneta–Heyde theorem.

1. $Z_n/c_n$ converges almost surely to a finite nonnegative random variable $U$.
2. $\mathbb P(U=0)=q$.
3. $c_{n+1}/c_n\to m$.

With $\log$ the natural logarithm, put $H=\sum_{k\ge1}k\log k\,\nu(\{k\})$.
If $H < \infty$, then $c_n/m^n$ converges to a constant $c\in(0,\infty)$.
If $H=\infty$, then $c_n/m^n\to0$.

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

- [Two limits for Galton–Watson generation sizes on survival](two-normalizations-on-galton-watson-survival.md)
- [Ratio of two normalizations on an event of positive probability](ratio-of-normalizations-on-a-positive-probability-event.md)
- [Measure](../../../MeasureTheory/measures/measures-and-countable-additivity/measures/measure.md)
- [Intersecting a set with one that contains almost all of it](../../../MeasureTheory/measures/measures-and-countable-additivity/measures/intersection-with-a-relatively-conull-set.md)
- [Countable subadditivity of a measure](../../../MeasureTheory/measures/measures-and-countable-additivity/measures/measure-i-union-le.md)

## Expansion

It remains to check the comparison from the Seneta–Heyde and Kesten–Stigum
theorems. On survival verify that the two almost-sure limits are positive and
finite in the finite-moment case, and that only the mean normalization has zero
limit in the infinite-moment case. Check how this determines the sign of the
deterministic limit. A settled source stating the comparison directly is still
sought as an alternative to this derivation.

## Sources

This result is derived here. The references below concern the conventions for
normalizing Galton–Watson generation sizes.

- K. B. Athreya and P. E. Ney, *Branching Processes*, Springer (1972), Chapter I, Section 10, <https://doi.org/10.1007/978-3-642-65371-1> (not read; unverified).
- C. C. Heyde, "Extension of a result of Seneta for the super-critical Galton–Watson process", Annals of Mathematical Statistics 41 (1970), 739–742, <https://doi.org/10.1214/aoms/1177697127> (not read; unverified).
