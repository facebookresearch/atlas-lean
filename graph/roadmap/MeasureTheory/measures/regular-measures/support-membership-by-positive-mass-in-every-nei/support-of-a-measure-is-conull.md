# The support of a measure on a hereditarily Lindelöf space is conull

Let $X$ be a topological space with a measurable space structure, and suppose $X$ is hereditarily Lindelöf: every subset of $X$ is Lindelöf, so every open cover of it has a countable subcover. Let $\mu$ be a measure on $X$ and $\operatorname{supp}\mu$ its support, the set of points every neighbourhood of which has strictly positive $\mu$-mass. Then the complement of the support is $\mu$-null:

$$\mu\big(X \setminus \operatorname{supp}\mu\big) = 0.$$

No finiteness of $\mu$ is assumed.

## Sources

- The mathlib Community, *mathlib4* at revision fc4f59e577feb1a4956671bc04ac18aaaf8cd842, [`MeasureTheory.Measure.measure_compl_support`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/MeasureTheory/Measure/Support.lean#L202 "MeasureTheory.Measure.measure_compl_support").
