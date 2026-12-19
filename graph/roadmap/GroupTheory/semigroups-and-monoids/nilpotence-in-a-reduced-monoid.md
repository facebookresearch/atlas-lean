# Nilpotence in a reduced monoid with zero

Let $M$ be a monoid with an absorbing zero: $0x=x0=0$ for all $x\in M$. Assume $M$ is reduced, meaning that any element with a power equal to zero must itself be zero. Then for each $x\in M$,

$$
x\text{ is nilpotent}\quad\Longleftrightarrow\quad x=0.
$$

Here nilpotence means $x^n=0$ for some integer $n\ge 0$, with $x^0=1$. Multiplication need not commute and $0=1$ is allowed.

## Sources

- Mathlib: [isNilpotent_iff_eq_zero](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Algebra/GroupWithZero/Basic.lean#L205 "isNilpotent_iff_eq_zero"); [IsNilpotent](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Algebra/GroupWithZero/Basic.lean#L152 "IsNilpotent") and [IsReduced](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Algebra/GroupWithZero/Basic.lean#L190 "IsReduced") for the conventions.
