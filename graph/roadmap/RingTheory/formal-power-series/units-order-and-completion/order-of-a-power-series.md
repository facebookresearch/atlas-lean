# Order of a formal power series

For a field $A$ and a series $f=\sum_{i\geq 0}a_i X^i\in A[[X]]$, the *order* of $f$ takes values in $\mathbb N\cup\{\infty\}$. If $f=0$, set $\operatorname{ord}(f)=\infty$; otherwise set

$$
\operatorname{ord}(f)=\min\{i\geq 0:a_i\ne 0\}.
$$

## Remarks

The same definition applies over any unital semiring in the pinned [PowerSeries.order](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RingTheory/PowerSeries/Order.lean#L49 "PowerSeries.order").

## Sources

- University of Oregon, [*Math 444: Final Exam Solutions*](https://pages.uoregon.edu/adding/courses/444-16/final_exam_sol.pdf), PDF of 6 December 2016, Problem 3, p. 4, for nonzero series over the rational numbers.
- P. Stevenhagen, [*Local Fields*](https://websites.math.leidenuniv.nl/algebra/localfields.pdf), version of 23 September 2026, §1, after Proposition 1.23 on p. 16 and Example 1.25 on p. 17, for the order valuation of the Laurent series field and its value at zero.
- Pinned Mathlib: [PowerSeries.order](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RingTheory/PowerSeries/Order.lean#L49 "PowerSeries.order"), for the stated definition over semirings.
