# Continuous functions equal almost everywhere agree everywhere

Let $X$ have both a topology and a measurable structure, and let $\mu$ be a measure on $X$ for which every nonempty open set has positive measure. No compatibility between the two structures is assumed. Let $Y$ be a Hausdorff topological space.

If $g,h:X\to Y$ are continuous and $g(x)=h(x)$ for $\mu$-almost every $x$, then $g=h$ on all of $X$.

## Sources

- Mathlib at `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`: [`MeasureTheory.Measure.eq_of_ae_eq`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/MeasureTheory/Measure/OpenPos.lean#L127-L130), with the [positivity condition](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/MeasureTheory/Measure/OpenPos.lean#L37-L39).
