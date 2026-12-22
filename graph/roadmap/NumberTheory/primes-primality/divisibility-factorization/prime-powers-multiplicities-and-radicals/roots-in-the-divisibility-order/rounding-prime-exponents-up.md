# Rounding prime exponents up

For natural numbers $n>0$ and $a>0$, let $e_p$ denote the exponent of the prime $p$ in $a$. The ceiling $n$th root in the divisibility order is the product of $p^{\lceil e_p/n\rceil}$ over the prime divisors of $a$. It is one for $a=1$ and $n>0$, and is defined as zero if $a=0$ or $n=0$.

Source: Mathlib, [`Nat.ceilRoot`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Data/Nat/Factorization/Root.lean#L112 "Nat.ceilRoot").
