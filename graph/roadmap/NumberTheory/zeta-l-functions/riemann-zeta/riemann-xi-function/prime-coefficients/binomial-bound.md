# Power-of-two bound for binomial coefficients

For all nonnegative integers $m,k$, including $m=0$,

$$
\binom{m}{k}\le 2^m.
$$

The binomial coefficient is zero for $k>m$.

## Sources

- Mathlib, [`Nat.choose_le_two_pow`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Data/Nat/Choose/Bounds.lean#L96-L99) and [`Nat.choose_eq_zero_of_lt`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Data/Nat/Choose/Basic.lean#L86).
