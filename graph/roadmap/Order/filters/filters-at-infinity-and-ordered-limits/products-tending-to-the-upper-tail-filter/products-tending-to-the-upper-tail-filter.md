# Products tending to the upper-tail filter

Let $M$ be a partially ordered semiring with compatible ordered-ring structure. Let $F$ be a filter on a type $X$, and let $f,g:X\to M$. A function $h:X\to M$ tends along $F$ to the upper-tail filter if for every threshold $b\in M$, its values are eventually at least $b$ along $F$. If $f$ and $g$ both tend along $F$ to the upper-tail filter, then the pointwise product $x\mapsto f(x)g(x)$ tends along $F$ to the upper-tail filter.

## Sources

- Mathlib, [`Filter.Tendsto.atTop_mul_atTop₀`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Order/Filter/AtTopBot/Ring.lean#L28 "Filter.Tendsto.atTop_mul_atTop₀").
