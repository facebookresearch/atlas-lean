# Positivity of the bolt stiffness fraction

Let $k_b > 0$ and $k_m > 0$ be the real axial stiffnesses of the bolt and the clamped
members in the parallel-spring model. Then the combined stiffness satisfies
$k_b + k_m > 0$, and the [bolt stiffness fraction](bolt-stiffness-fraction.md) satisfies

$$
0 < C = \frac{k_b}{k_b + k_m}.
$$

This bound depends only on positivity of the two stiffnesses and not on any applied
load or preload.

## Depends on

- [Bolt stiffness fraction](bolt-stiffness-fraction.md)

## Proof depends on

- Positivity of a quotient of positive real numbers (`div_pos` in Mathlib,
  `Algebra/Order/GroupWithZero/Basic.lean`).

## Sources

- Derived here from the [stiffness convention](README.md#sources).
