# Ratio of two normalizations on an event of positive probability

Let $S$ be an event of positive probability on a probability space. Let $X_n$
be nonnegative real random variables, and let $a_n,b_n$ be positive
deterministic real numbers for $n\ge1$. Suppose that almost surely on $S$,

$$
\frac{X_n}{a_n}\longrightarrow U,\qquad
\frac{X_n}{b_n}\longrightarrow V,
$$

where $U,V$ are finite real random variables with $U>0$ and $V\ge0$
almost surely on $S$. Then there is a deterministic $r\in[0,\infty)$ such that

$$
\frac{a_n}{b_n}\longrightarrow r
\quad\text{and}\quad
V=rU\quad\text{almost surely on }S.
$$

## Depends on

- [Probability measure](../../foundations/probability-measures/is-probability-measure.md)
- [Measurable function](../../../MeasureTheory/measurable-spaces/measurable-spaces-and-measurable-functions/measurable-functions/measurable.md)
- [Almost everywhere](../../../MeasureTheory/measures/measures-and-countable-additivity/measures/ae.md)
- [Convergence to a real limit](../../../Analysis/sequences-and-series/limits-of-real-sequences/limit.md)

## Proof depends on

- [Measure](../../../MeasureTheory/measures/measures-and-countable-additivity/measures/measure.md)
- [Intersecting a set with one that contains almost all of it](../../../MeasureTheory/measures/measures-and-countable-additivity/measures/intersection-with-a-relatively-conull-set.md)
- [Uniqueness of a Hausdorff limit](../../../Analysis/sequences-and-series/limits-of-real-sequences/unique-limit.md)
- [Countable subadditivity of a measure](../../../MeasureTheory/measures/measures-and-countable-additivity/measures/measure-i-union-le.md)

## Expansion

It remains to check that the joint convergence and sign conditions hold on a
nonempty subset of $S$. Verify convergence of the deterministic ratio from one
such outcome and identify its limit on all the others, allowing $V=0$ and
zeros among the initial $X_n$.

## Sources

This result is derived here. The references below concern the conventions for
normalizing Galton–Watson generation sizes.

- K. B. Athreya and P. E. Ney, *Branching Processes*, Springer (1972), Chapter I, Section 10, <https://doi.org/10.1007/978-3-642-65371-1> (not read; unverified).
- C. C. Heyde, "Extension of a result of Seneta for the super-critical Galton–Watson process", Annals of Mathematical Statistics 41 (1970), 739–742, <https://doi.org/10.1214/aoms/1177697127> (not read; unverified).
