# Bolt tension increase and clamping force loss in the closed-joint trial

Consider the [closed-joint trial](compatible-deformation-of-a-preloaded-joint.md) with
positive real bolt stiffness $k_b$, member stiffness $k_m$ and preload $F_i$.
Apply a real axial tensile load $P\ge 0$ at the outer faces with no change in temperature.
Let $x$ be a real displacement satisfying $k_b x+k_m x=P$ and let
$C=k_b/(k_b+k_m)$ be the [bolt stiffness fraction](bolt-stiffness-fraction.md).

The trial increase in bolt tension and the trial reduction in clamping force are,
respectively,

$$
k_b x=CP,\qquad k_m x=(1-C)P.
$$

Both increments vanish at zero load. The second identity still gives the trial
reduction even when $k_m x>F_i$. Beyond contact loss, these increments describe
only the algebraic trial. The [contact rule](compatible-deformation-of-a-preloaded-joint.md)
determines the actual forces.

## Depends on

- [Compatible deformation of a preloaded bolted joint](compatible-deformation-of-a-preloaded-joint.md),
  for the common displacement, force balance and contact rule
- [Bolt stiffness fraction](bolt-stiffness-fraction.md)

## Proof depends on

- [Displacement in the closed-joint trial](closed-joint-trial-displacement.md),
  for the solution of the balance equation

## Expansion

Identify the bolt increment and the member unloading separately. Include $P=0$
without dividing by the applied load, and keep the sign convention that unloading
is a reduction in compression.

## Sources

Both identities are derived here from the [closed-joint equations](README.md#sources).
The cited reports supply the model and the force conventions.
