# Projection deficit and the torque Jacobian

Fix the gimbal angles of $m\ge 3$ single-gimbal control moment gyroscopes with common rotor momentum magnitude $h_0>0$. Write $g_i,h_i$ for the perpendicular unit gimbal and spin axes and $t_i=g_i\times h_i$ for the unit torque axis of rotor $i$. Let $C=h_0[t_1\;\cdots\;t_m]$ be the torque Jacobian.

For every unit vector $u\in\mathbb R^3$, the projection deficit satisfies

$$
D(u)=h_0^2\sum_{i=1}^m (u^\top t_i)^2=\|C^\top u\|_2^2.
$$

## Depends on

- [Projection deficit of a CMG cluster](cmg-projection-deficit.md)
- [Single-gimbal control moment gyroscope dynamics and torque Jacobian](../spacecraft-attitude-dynamics-and-control/single-gimbal-cmg-dynamics-and-torque-jacobian.md)

## Proof depends on

- [Deficit in the squared projection of a rotor](squared-projection-deficit-of-a-rotor.md)

## Expansion

Check the sum over the rotors against the coordinates of $C^\top u$, including the factor $h_0^2$.

## Sources

The identity is derived here using the single-gimbal Jacobian convention.
