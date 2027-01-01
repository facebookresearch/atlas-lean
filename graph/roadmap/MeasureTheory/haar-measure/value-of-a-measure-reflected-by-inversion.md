# Value of a measure reflected by inversion

Let $G$ be a measurable space with a measurable operation $x\mapsto x^{-1}$ satisfying $(x^{-1})^{-1}=x$ for every $x\in G$. Let $\mu$ be a measure on $G$ and let $\check{\mu}$ be its pushforward under this operation. For every subset $E\subseteq G$, write $E^{-1}=\{x^{-1}:x\in E\}$. Then

$$
\check{\mu}(E)=\mu(E^{-1}).
$$

Both measures are evaluated by their associated outer measures, so $E$ need not be measurable. The formula includes the empty set and requires neither a group structure nor invariance of $\mu$ under inversion.

## Sources

- Mathlib, [`MeasureTheory.Measure.inv_apply`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/MeasureTheory/Group/Measure.lean#L351-L352 "MeasureTheory.Measure.inv_apply").
