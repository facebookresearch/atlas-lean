# Removing the initial power of the variable

Let $A$ be a semiring with identity and let $f=\sum_{i\geq0}a_iX^i\in A[[X]]$. If $f$ is nonzero, let $n$ be its order, the least $i$ with $a_i\ne0$; when $f=0$, use $n=0$. Then

$$
X^n\left(\sum_{j\geq0}a_{n+j}X^j\right)=f.
$$

## Sources

- University of Oregon, [*Math 444: Final Exam Solutions*](https://pages.uoregon.edu/adding/courses/444-16/final_exam_sol.pdf), PDF of 6 December 2016, Problem 3(e), first displayed factorization in the solution, p. 6, for nonzero rational series.
- V. Shoup, [*A Computational Introduction to Number Theory and Algebra*](https://shoup.net/ntb/ntb-v2.pdf), version 2 (2008), §16.8.2, proof of Theorem 16.29, p. 448, for factoring off the initial power of a series with invertible initial coefficient.
- Pinned Mathlib: [PowerSeries.X_pow_order_mul_divXPowOrder](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RingTheory/PowerSeries/Order.lean#L300 "PowerSeries.X_pow_order_mul_divXPowOrder"), for the identity over semirings, with the exponent taken to be zero for the zero series.
