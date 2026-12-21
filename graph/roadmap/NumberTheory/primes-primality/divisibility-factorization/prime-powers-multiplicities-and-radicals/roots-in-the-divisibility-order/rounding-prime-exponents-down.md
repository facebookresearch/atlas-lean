# Rounding prime exponents down

For natural numbers $n$ and $a$ with $n>0$ and $a>0$, write $a=\prod_p p^{e_p}$ over its prime divisors. Its flooring $n$th root in the divisibility order is $\prod_p p^{\lfloor e_p/n\rfloor}$. The empty product at $a=1$ is one; if $n=0$ or $a=0$, the function returns zero.

Source: Mathlib, [`Nat.floorRoot`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Data/Nat/Factorization/Root.lean#L53 "Nat.floorRoot").
