# Congruence modulo multiples of a group element

Let $p,a,b$ belong to an additive abelian group. Write $a\equiv b\pmod p$ when $ip+a=jp+b$ for some nonnegative integers $i,j$. Then $a\equiv b\pmod p$ if and only if there is an integer $m$ with $mp=b-a$. The modulus $p$ may be zero.

## Idea

Think of two representatives as equivalent when they differ by whole multiples of the period. The quotient records the common class; division and multiplication change how the period is measured.

## Statements

- [An integer-multiple test for additive congruence](an-integer-multiple-test-for-additive-congruence.md) — `AddCommGroup.modEq_iff_zsmul`.
- [Symmetry of congruence in an additive monoid](symmetry-of-congruence-in-an-additive-monoid.md)
- [Congruence is equality modulo the cyclic subgroup](congruence-is-equality-modulo-the-cyclic-subgrou.md)
- [Right division changes the modulus](right-division-changes-the-modulus.md)
- [Right multiplication changes the modulus](right-multiplication-changes-the-modulus.md)

## In Mathlib

- [The form with unequal quotient classes](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/GroupTheory/QuotientGroup/ModEq.lean#L34 "AddCommGroup.not_modEq_iff_ne_mod_zmultiples")
