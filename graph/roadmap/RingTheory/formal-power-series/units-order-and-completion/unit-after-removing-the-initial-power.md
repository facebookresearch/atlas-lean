# The remaining factor of a nonzero series over a field is a unit

Let $k$ be a field. For a nonzero series $f=\sum_{i\geq0}a_iX^i\in k[[X]]$, put $n=\min\{i:a_i\ne0\}$. The series remaining after removal of the initial factor $X^n$, namely $\sum_{j\geq0}a_{n+j}X^j$, is a unit of $k[[X]]$.

## Sources

- V. Shoup, [*A Computational Introduction to Number Theory and Algebra*](https://shoup.net/ntb/ntb-v2.pdf), version 2 (2008), §16.8.2, proof of Theorem 16.29, p. 448, for the power series left after removing the initial power.
- University of Oregon, [*Math 444: Final Exam Solutions*](https://pages.uoregon.edu/adding/courses/444-16/final_exam_sol.pdf), PDF of 6 December 2016, Problem 3(e), p. 6, for the rational coefficient field.
- Pinned Mathlib: [PowerSeries.isUnit_divided_by_X_pow_order](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RingTheory/PowerSeries/Inverse.lean#L219 "PowerSeries.isUnit_divided_by_X_pow_order"), for nonzero series over a field.
