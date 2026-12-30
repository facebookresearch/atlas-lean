# A vanishing exponent for a sum of commuting elements

Let $R$ be a semiring, let $x,y\in R$ commute under multiplication, and let $m,n$ be natural numbers satisfying $x^m=0$ and $y^n=0$. Then $(x+y)^{m+n-1}=0$, with natural-number subtraction truncated at zero and zeroth powers equal to one. No positivity of $m$ or $n$ is assumed: if either exponent is zero, its hypothesis forces $1=0$.

## Sources

- Mathlib, [`Commute.add_pow_add_eq_zero_of_pow_eq_zero`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RingTheory/Nilpotent/Basic.lean#L153 "Commute.add_pow_add_eq_zero_of_pow_eq_zero").
