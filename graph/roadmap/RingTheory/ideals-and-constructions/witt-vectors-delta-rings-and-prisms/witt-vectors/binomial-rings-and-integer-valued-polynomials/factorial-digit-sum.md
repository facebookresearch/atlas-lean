# The prime exponent in a factorial from the digit sum

Let $p$ be prime and $n$ a nonnegative integer. Write $s_p(n)$ for the sum of the digits of $n$ in base $p$, and $v_p(n!)$ for the exponent of $p$ in the prime factorization of $n!$. Then

$$
(p-1)v_p(n!)=n-s_p(n).
$$

Subtraction on the right is natural-number subtraction, truncated at zero. For $n=0$ the digit sum is empty and $v_p(0!)=0$.

## Sources

- Mathlib, [Nat.sub_one_mul_factorization_factorial](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Data/Nat/Choose/Factorization.lean#L60 "Nat.sub_one_mul_factorization_factorial").
