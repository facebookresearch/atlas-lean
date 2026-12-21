# A unit lower bound for a monoid factor

Let $M$ be a preordered commutative monoid with order-compatible multiplication. Let $F$ be a filter on a type $X$, and let $f,g:X\to M$. A function $h:X\to M$ tends along $F$ to the upper-tail filter if for every threshold $b\in M$, its values are eventually at least $b$ along $F$. If $f$ is eventually at least one along $F$ and $g$ tends along $F$ to the upper-tail filter, then the pointwise product $x\mapsto f(x)g(x)$ tends along $F$ to the upper-tail filter.

## Sources

- Mathlib, [`Filter.Tendsto.one_eventuallyLE_mul_atTop`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Order/Filter/AtTopBot/Monoid.lean#L31 "Filter.Tendsto.one_eventuallyLE_mul_atTop").
