# Almost-everywhere properties hold on a dense set for measures positive on open sets

Let $X$ have a topology and a $\sigma$-algebra, and let $\mu$ be a measure on $X$ for which every nonempty open set has positive outer measure. Let $P$ be a property of points of $X$. If $P(x)$ holds for $\mu$-almost every $x$, then the set $\{x\in X:P(x)\}$ is dense in $X$.

Here the almost-everywhere hypothesis means that the exceptional set has outer measure zero. Neither the open sets nor the set where $P$ holds need be measurable.

## Sources

- Mathlib v4.36.0, [`MeasureTheory.Measure.dense_of_ae`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/MeasureTheory/Measure/OpenPos.lean#L108-L109) in `Mathlib.MeasureTheory.Measure.OpenPos`. The positivity assumption is [`MeasureTheory.Measure.IsOpenPosMeasure`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/MeasureTheory/Measure/OpenPos.lean#L38-L39).
