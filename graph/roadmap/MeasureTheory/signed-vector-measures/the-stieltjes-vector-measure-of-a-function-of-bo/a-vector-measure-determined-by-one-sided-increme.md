# A vector measure determined by one-sided increments

Let $X$ be a densely linearly ordered space with its order topology and Borel sigma-algebra, a countable topological base and compact closed bounded intervals. A function $f$ of bounded variation on all of $X$, with values in a complete normed additive commutative group, determines a vector measure. For $a\le b$ its value on $(a,b]$ is $f(b+)-f(a+)$, the difference of right limits. If $m$ is a least element, its singleton receives $f(m+)-f(m)$ rather than necessarily zero. At a greatest element the right limit uses the value there. Empty intervals and all nonmeasurable sets get zero; a constant function gives the zero vector measure.

Source: Mathlib, [`BoundedVariationOn.vectorMeasure`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/MeasureTheory/VectorMeasure/BoundedVariation.lean#L119 "BoundedVariationOn.vectorMeasure").
