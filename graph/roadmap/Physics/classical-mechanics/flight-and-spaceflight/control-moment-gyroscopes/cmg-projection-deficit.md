# Projection deficit of a CMG cluster

Fix a cluster of $m\ge 3$ single-gimbal control moment gyroscopes (CMGs) of common rotor momentum magnitude $h_0>0$. For each $1\le i\le m$ let $g_i$ be the fixed unit gimbal axis in $\mathbb R^3$. The unit spin axis $\hat h_i(\varphi)$ rotates about $g_i$ in the plane perpendicular to it, with gimbal angle $\varphi$ measured in radians modulo $2\pi$.

At a configuration $\delta=(\delta_1,\ldots,\delta_m)$ write $h_i=\hat h_i(\delta_i)$ and $t_i=g_i\times h_i$ for the unit spin and torque axes. The torque Jacobian is $C=h_0[t_1\;\cdots\;t_m]$.

For a unit vector $u\in\mathbb R^3$ put $p_i(u)=\sqrt{1-(u^\top g_i)^2}$. Define the **projection deficit** in direction $u$ by

$$
D(u)=h_0^2\sum_{i=1}^m\bigl(p_i(u)^2-(u^\top h_i)^2\bigr).
$$

## Depends on

- [Single-gimbal control moment gyroscope dynamics and torque Jacobian](../spacecraft-attitude-dynamics-and-control/single-gimbal-cmg-dynamics-and-torque-jacobian.md)

## Proof depends on

None.

## Sources

The rotor and Jacobian conventions are those of the linked ATLAS page on single-gimbal dynamics. The projection deficit formula and its range are derived here.
