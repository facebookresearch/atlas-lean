# Order of a product of formal power series

Let $A$ be a commutative integral domain, and let $f$ and $g$ be nonzero elements of $A[[X]]$. Then

$$
\operatorname{ord}(fg)=\operatorname{ord}(f)+\operatorname{ord}(g).
$$

Here the order of a nonzero series is the index of its first nonzero coefficient.

## Remarks

The pinned [PowerSeries.order_mul](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RingTheory/PowerSeries/Order.lean#L388 "PowerSeries.order_mul") allows both factors to be zero or nonzero over a unital semiring without zero divisors. Multiplication need not commute; zero has infinite order, with infinity absorbing for addition.

## Sources

- University of Oregon, [*Math 444: Final Exam Solutions*](https://pages.uoregon.edu/adding/courses/444-16/final_exam_sol.pdf), PDF of 6 December 2016, Problem 3(a), p. 4, for nonzero rational series.
- V. Shoup, [*A Computational Introduction to Number Theory and Algebra*](https://shoup.net/ntb/ntb-v2.pdf), version 2 (2008), §16.8.2, proof of Theorem 16.28, p. 448, for the first nonzero coefficient of the product over a commutative integral domain.
- Pinned Mathlib: [PowerSeries.order_mul](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RingTheory/PowerSeries/Order.lean#L388 "PowerSeries.order_mul"), for the equality over semirings without zero divisors, including zero factors.
