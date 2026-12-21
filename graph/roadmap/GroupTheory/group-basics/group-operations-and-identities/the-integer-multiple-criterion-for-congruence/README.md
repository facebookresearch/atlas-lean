# The integer-multiple criterion for congruence

Let $p,a,b$ belong to an additive abelian group. Write $a\equiv b\pmod p$ when $ip+a=jp+b$ for some nonnegative integers $i,j$. Then $a\equiv b\pmod p$ if and only if there is an integer $m$ with $mp=b-a$. The modulus $p$ may be zero.

## Idea

Think of adding $p$ as taking one step. In a monoid one can compare two forward walks by asking whether they meet. In a group one can run a walk backwards, so a single signed step count records the gap.

## Statements

- [An integer-multiple test for additive congruence](an-integer-multiple-test-for-additive-congruence.md) — `AddCommGroup.modEq_iff_zsmul`.
- [Symmetry of congruence in an additive monoid](symmetry-of-congruence-in-an-additive-monoid.md) — establishes symmetry already in a commutative additive monoid, without the subtraction used in the main criterion.
- [Congruence is equality modulo the cyclic subgroup](congruence-is-equality-modulo-the-cyclic-subgrou.md) — expresses the integer-multiple test as equality in the quotient by the subgroup of multiples.
- [Right division changes the modulus](right-division-changes-the-modulus.md) — describes how right division changes the modulus of this congruence in a division semiring.
- [Right multiplication changes the modulus](right-multiplication-changes-the-modulus.md) — complements the division rule by tracking the modulus under right multiplication by a nonzero scalar.

## In Mathlib

- [The form with unequal quotient classes](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/GroupTheory/QuotientGroup/ModEq.lean#L34 "AddCommGroup.not_modEq_iff_ne_mod_zmultiples")
