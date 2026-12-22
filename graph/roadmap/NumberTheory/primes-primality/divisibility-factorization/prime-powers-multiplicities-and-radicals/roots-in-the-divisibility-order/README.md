# Roots in the divisibility order

For natural numbers $n$ and $a$ with $n>0$ and $a>0$, write $a=\prod_p p^{e_p}$ over its prime divisors. Its flooring $n$th root in the divisibility order is $\prod_p p^{\lfloor e_p/n\rfloor}$. The empty product at $a=1$ is one; if $n=0$ or $a=0$, the function returns zero.

## Idea

For $72=2^3\cdot3^2$, the flooring square root is $2\cdot3=6$ and the ceiling square root is $2^2\cdot3=12$. The rounding happens to each exponent, not to the real number $\sqrt{72}$: $6^2$ divides $72$, and $72$ divides $12^2$.

## Statements

- [Rounding prime exponents down](rounding-prime-exponents-down.md) — `Nat.floorRoot`.
- [Rounding prime exponents up](rounding-prime-exponents-up.md) — `Nat.ceilRoot`; gives the companion construction with upward rather than downward rounding.

## In Mathlib

- [`Nat.pow_dvd_iff_dvd_floorRoot`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Data/Nat/Factorization/Root.lean#L87 "Nat.pow_dvd_iff_dvd_floorRoot") — $x^n$ divides $a$ exactly when $x$ divides the flooring root, including the zero conventions.
- [`Nat.dvd_pow_iff_ceilRoot_dvd`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Data/Nat/Factorization/Root.lean#L153 "Nat.dvd_pow_iff_ceilRoot_dvd") — for $n>0$, $a$ divides $x^n$ exactly when the ceiling root divides $x$.
