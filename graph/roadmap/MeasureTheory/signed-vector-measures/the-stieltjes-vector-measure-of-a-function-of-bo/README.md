# The Stieltjes vector measure of a function of bounded variation

Let $X$ be a densely linearly ordered space with its order topology and Borel sigma-algebra, a countable topological base and compact closed bounded intervals. A function $f$ of bounded variation on all of $X$, with values in a complete normed additive commutative group, determines a vector measure. For $a\le b$ its value on $(a,b]$ is $f(b+)-f(a+)$, the difference of right limits. If $m$ is a least element, its singleton receives $f(m+)-f(m)$ rather than necessarily zero. At a greatest element the right limit uses the value there. The interval $(a,a]$ is empty and has value zero, whereas $[a,a]=\{a\}$ has value $f(a+)-f(a-)$, the right limit minus the left limit, and can carry an atom. On an empty or one-point order the vector measure is zero: at the unique point of a one-point order the right limit equals the function value, so the least-point correction vanishes. Nonmeasurable sets get zero, and a constant function gives the zero vector measure.

## Idea

A jump contributes an atom. Using the right limits gives the intended increments on half-open intervals, but those intervals cannot detect an atom at a least element. The construction therefore adds that atom separately when it exists.

## Statements

- [A vector measure determined by one-sided increments](a-vector-measure-determined-by-one-sided-increme.md)

## In Mathlib

- [`BoundedVariationOn.vectorMeasure_bilinear_comp_eq`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/MeasureTheory/VectorMeasure/IntegrationByParts.lean#L161 "BoundedVariationOn.vectorMeasure_bilinear_comp_eq") gives a product rule for a continuous real bilinear pairing of two bounded-variation functions in real Banach spaces with a real Banach target: the measure of their paired function sums the first measure paired with the second function’s right limit and the second measure paired with the first function’s left limit.
