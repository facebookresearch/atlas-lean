# Scaling a finite sum of extended reals

Let $S$ be a finite set of indices, let $f$ take extended real values, and let $a$ be any extended real number. If $0\le f(i)$ for every $i\in S$, then $(\sum_{i\in S} f(i))\cdot a=\sum_{i\in S}(f(i)\cdot a)$. The arithmetic uses the convention that zero times either infinity is zero.

## Sources

- Mathlib, [`EReal.sum_mul_of_nonneg`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Data/EReal/BigOperators.lean#L30 "EReal.sum_mul_of_nonneg").
