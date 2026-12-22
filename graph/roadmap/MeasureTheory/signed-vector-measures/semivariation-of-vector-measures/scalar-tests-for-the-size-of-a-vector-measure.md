# Scalar tests for the size of a vector measure

Let $\mu$ be a vector measure on a measurable space $X$ with values in a real normed space $E$. Its semivariation on a set $S$ is the supremum of the variations on $S$ of the real signed measures obtained by applying a continuous linear functional on $E$ of norm at most one to every value of $\mu$. The supremum is taken in $[0,\infty]$. Each scalar variation is a measure: on a nonmeasurable $S$ its value is the infimum of its values on measurable supersets of $S$, not the zero value assigned by a vector measure itself on nonmeasurable sets. On the empty set the semivariation is zero.

Source: Mathlib, [`MeasureTheory.VectorMeasure.semivariation`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/MeasureTheory/VectorMeasure/Variation/Semivariation.lean#L52 "MeasureTheory.VectorMeasure.semivariation").
