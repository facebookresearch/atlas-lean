# Total variation of a measure given by an integrable density

Let $\mu$ be a positive measure on a measurable space $X$, let $V$ be a complete real normed vector space, and let $h:X\to V$ be Bochner integrable with respect to $\mu$. The vector measure with values $\nu(A)=\int_A h\,d\mu$ on measurable sets has the following equality of positive measures:

$$|\nu|=\|h\|\,\mu.$$

The right side assigns $\int_A\|h(x)\|\,d\mu(x)$ to each measurable $A$.

## Sources

- Sheldon Axler, [*Measure, Integration & Real Analysis*](https://measure.axler.net/), Springer GTM 282 (2020), §9A, result 9.10, pp. 260–261 (real and complex scalar densities).
- The mathlib Community, [`MeasureTheory.Measure.variation_withDensityᵥ` at the pinned revision](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/MeasureTheory/VectorMeasure/WithDensityVec.lean#L349).
