# The bolt stiffness fraction lies strictly between zero and one

Let $k_b>0$ and $k_m>0$ be the real axial stiffnesses of the bolt and the clamped
members in the parallel-spring model. The
[bolt stiffness fraction](bolt-stiffness-fraction.md) satisfies

$$
0 < C = \frac{k_b}{k_b+k_m} < 1.
$$

## Depends on

- [Bolt stiffness fraction](bolt-stiffness-fraction.md)

## Proof depends on

- The lower bound uses `div_pos` (Mathlib, `Algebra/Order/GroupWithZero/Basic.lean`, line 891).
- The upper bound uses `div_lt_one` (Mathlib, `Algebra/Order/Field/Basic.lean`, line 47).

## Expansion

Distinguish the positivity of the numerator from the strict comparison with the
combined stiffness. Both bounds concern stiffnesses alone.

## Sources

The bounds are derived here from the [stiffness convention](README.md#sources).
