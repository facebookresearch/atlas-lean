# Almost-everywhere properties under a pushforward

Let $\mu$ be a measure on a measurable space $X$ and let $Y$ be a measurable space. Suppose $f:X\to Y$ agrees $\mu$-almost everywhere with a measurable map. Write $f_*\mu$ for the image measure, computed using such a measurable representative.

For a property $P$ on $Y$ with measurable truth set $\{y\in Y:P(y)\}$, the property holds for $f_*\mu$-almost every $y$ if and only if $P(f(x))$ holds for $\mu$-almost every $x$.

## Sources

- [Mathlib, `MeasureTheory.ae_map_iff`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/MeasureTheory/Measure/Map.lean#L247-L249).
