# Upper bound on the bolt stiffness fraction

Let $k_b > 0$ and $k_m > 0$ be the real axial stiffnesses of the bolt and the clamped
members in the parallel-spring model. Then $k_b < k_b + k_m$, the
[bolt stiffness fraction](bolt-stiffness-fraction.md) satisfies

$$
C = \frac{k_b}{k_b + k_m} < 1,
$$

and consequently the member stiffness fraction satisfies

$$
1 - C = \frac{k_m}{k_b + k_m} > 0.
$$

This bound depends only on positivity of the two stiffnesses and not on any applied
load or preload.

## Depends on

- [Bolt stiffness fraction](bolt-stiffness-fraction.md)

## Proof depends on

- Strict quotient bound below one (`div_lt_one` in Mathlib,
  `Algebra/Order/Field/Basic.lean`).

## Sources

- Derived here from the [stiffness convention](README.md#sources).
