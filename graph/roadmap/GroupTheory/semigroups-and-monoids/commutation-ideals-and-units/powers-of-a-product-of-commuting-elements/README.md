# Powers of a product of commuting elements

Let $a$ and $b$ be elements of a monoid satisfying $ab=ba$. For every nonnegative integer $n$, $(ab)^n=a^n b^n$, including $n=0$. The rest of the monoid need not be commutative.

## Idea

In a word made by repeating $ab$, the two kinds of letters can be collected separately because $a$ and $b$ commute. One never has to exchange two unrelated elements of the monoid.

Sources:

- [Mathlib, `Commute.mul_pow`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Algebra/Group/Commute/Defs.lean#L151 "Commute.mul_pow").
- [Mathlib, `Commute.pow_right`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Algebra/Group/Commute/Defs.lean#L127 "Commute.pow_right").

## Statements

- [Distributing a natural power over a commuting pair](distributing-a-natural-power-over-a-commuting-pa.md)
- [Commuting past successive powers of one factor](commuting-past-successive-powers-of-one-factor.md) — This permits moving a further copy of the first factor past the entire block of second factors when collecting a product power.

## In Mathlib

- [Commuting with an inverse in a group with zero](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Algebra/GroupWithZero/Commute.lean#L70 "Commute.inv_left_iff₀")
