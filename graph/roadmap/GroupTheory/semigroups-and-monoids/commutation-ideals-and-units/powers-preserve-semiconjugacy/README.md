# Powers preserve semiconjugacy

Let $a,x,y$ belong to a monoid. To say that $a$ semiconjugates $x$ to $y$ means that $ax=ya$. If this holds, then $ax^n=y^n a$ for every natural number $n$, including zero. No inverse of $a$ is required.

## Idea

In $ax^2$, move $a$ across the first $x$ using $ax=ya$, then across the second. Repeating that same move explains why a power of $x$ becomes the corresponding power of $y$.

Source: [Mathlib, `SemiconjBy.pow_right`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Algebra/Group/Semiconj/Defs.lean#L97 "SemiconjBy.pow_right").

## Statements

- [Carrying a factor past a natural power](carrying-a-factor-past-a-natural-power.md)
- [Semiconjugacy for integer powers in a group with zero](semiconjugacy-for-integer-powers-in-a-group-with.md) — For groups with zero this extends the power identity from nonnegative exponents to all integers.
