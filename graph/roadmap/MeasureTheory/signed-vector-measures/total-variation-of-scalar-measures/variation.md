# Total variation of a vector measure

Let $\nu$ be a vector measure on $(X,\mathcal S)$ with values in an extended-normed additive commutative monoid $V$ equipped with a Hausdorff topology. Its total variation $|\nu|$ is a positive measure on $X$. For each $E\in\mathcal S$, its mass is

$$|\nu|(E)=\sup_{\pi}\sum_{A\in\pi}\|\nu(A)\|_e,$$

where $\pi$ ranges over the finite partitions of $E$ into measurable sets and $\|\cdot\|_e$ is the norm with values in $[0,\infty]$. The empty partition gives mass zero on the empty set.

## Sources

- Sheldon Axler, [*Measure, Integration & Real Analysis*](https://measure.axler.net/), Springer GTM 282 (2020), §9A, definition 9.8, p. 259, and result 9.11, pp. 261–262 (scalar variation and its positive-measure property).
- The mathlib Community, [`MeasureTheory.VectorMeasure.variation` at the pinned revision](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/MeasureTheory/VectorMeasure/Variation/Defs.lean#L53).
