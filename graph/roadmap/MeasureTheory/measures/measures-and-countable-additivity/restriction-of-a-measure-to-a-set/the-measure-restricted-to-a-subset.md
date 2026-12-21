# The measure restricted to a subset

Given a measure $\mu$ on a measurable space $X$ and a subset $S\subseteq X$, the restriction $\mu|_S$ is a measure on the same measurable space. It is constructed from the restriction of the outer measure of $\mu$ to $S$: on each measurable set $T$ it has mass $\mu(T\cap S)$. The set $S$ need not be measurable.

Source: Mathlib, [`MeasureTheory.Measure.restrict`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/MeasureTheory/Measure/Restrict.lean#L50 "MeasureTheory.Measure.restrict").
