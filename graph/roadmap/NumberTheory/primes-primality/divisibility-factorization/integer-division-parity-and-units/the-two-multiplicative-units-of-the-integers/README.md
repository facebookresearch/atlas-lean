# The two multiplicative units of the integers

For an integer $u$, there exists an integer $v$ with $uv=1$ if and only if $u=1$ or $u=-1$.

## Idea

Look at absolute values in the equation $uv=1$: two nonnegative integers must multiply to one. The signs can both be positive or both negative.

## Statements

- [Which integers have integer reciprocals?](statement.md) — `Int.isUnit_iff`.

## In Mathlib

- [Among natural numbers only one is a unit](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Algebra/Group/Nat/Units.lean#L38 "Nat.isUnit_iff")
- [The two possibilities in the group of integer units](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Algebra/Ring/Int/Units.lean#L32 "Int.units_eq_one_or")
- [The absolute-value test for an integer to be a unit](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Data/Int/Order/Units.lean#L22 "Int.isUnit_iff_abs_eq")
