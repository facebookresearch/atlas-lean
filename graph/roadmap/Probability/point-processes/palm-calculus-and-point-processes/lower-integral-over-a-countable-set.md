# Lower integral over a countable set

Let $X$ be a measurable space in which every singleton is measurable,
$\mu$ a measure on $X$ and $S\subseteq X$ a countable set. For any
function $h:X\to[0,\infty]$, not necessarily measurable, the lower
Lebesgue integral with respect to the restriction of $\mu$ to $S$ is

$$
\int_S^- h\,d\mu=\sum_{s\in S} h(s)\,\mu(\{s\}).
$$

The sum is the supremum of the finite subsums, with empty sum zero
and $0\cdot\infty=\infty\cdot 0=0$.

## Sources

- Mathlib, [`MeasureTheory.lintegral_countable`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/MeasureTheory/Integral/Lebesgue/Countable.lean#L135-L141).
