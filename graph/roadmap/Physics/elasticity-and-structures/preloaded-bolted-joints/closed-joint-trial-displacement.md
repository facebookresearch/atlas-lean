# Displacement in the closed-joint trial

In the [closed-joint trial](compatible-deformation-of-a-preloaded-joint.md), let the bolt
stiffness $k_b$, member stiffness $k_m$ and preload $F_i$ be positive real numbers.
Apply a real axial tensile load $P\ge 0$ at the outer faces with no change in temperature.

A real displacement $x$ satisfies the force balance if and only if it is the
[spring displacement](../elasticity-boundary-value-problems/compliance-sensitivity-of-an-end-loaded-bar/tip-displacement.md)
for load $P$ and stiffness $k_b+k_m$. In symbols,

$$
k_b x+k_m x=P \quad\Longleftrightarrow\quad x=\frac{P}{k_b+k_m}.
$$

The trial displacement is nonnegative, including $x=0$ at $P=0$. The equivalence holds
even if the trial clamping force $F_i-k_m x$ is negative.

## Depends on

- [Compatible deformation of a preloaded bolted joint](compatible-deformation-of-a-preloaded-joint.md)
- [Tip displacement F / k of a spring under an end force](../elasticity-boundary-value-problems/compliance-sensitivity-of-an-end-loaded-bar/tip-displacement.md)

## Proof depends on

- The equivalence uses `eq_div_iff` (Mathlib, `Algebra/GroupWithZero/Units/Basic.lean`, line 352).
- The sign uses `div_nonneg` (Mathlib, `Algebra/Order/GroupWithZero/Basic.lean`, line 894).

## Expansion

Separate the two directions of the balance equation from the sign of the solution.
Keep the zero-load case and allow arbitrary real trial displacements in the equivalence.

## Sources

The equivalence and sign are derived here from the
[closed-joint model](README.md#sources). The trial calculation makes no claim about
the physical extension after separation.
