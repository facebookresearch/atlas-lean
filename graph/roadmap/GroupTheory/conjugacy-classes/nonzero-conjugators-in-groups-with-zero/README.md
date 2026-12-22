# Nonzero conjugators in groups with zero

Let $M$ be a group with zero: its multiplication is associative with identity, $0$ is absorbing and distinct from $1$, and the nonzero elements form a group. For any $a,b\in M$, the existence of a unit $u$ with $ua=bu$ is equivalent to the existence of $c\in M$ with $c\ne0$ and $cac^{-1}=b$. The nonzero requirement is on $c$, not on $a$ or $b$.

## Idea

Here being nonzero is exactly what makes a conjugating element invertible. Multiplying the witness equation on the right by that inverse turns it into the usual conjugation formula.

Source: Mathlib, [GroupWithZero.isConj_iff₀](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Algebra/GroupWithZero/Conj.lean#L25 "GroupWithZero.isConj_iff₀").

## Statements

- [A nonzero conjugator characterizes conjugacy](nonzero-conjugator.md) — `GroupWithZero.isConj_iff₀`.
- [Conjugation by a nonzero element preserves powers](powers-after-conjugation.md) — shows how taking a power interacts with the nonzero conjugator.
