# Deficit in the squared projection of a rotor

For a rotor $i$ in a cluster of $m\ge 3$ single-gimbal control moment gyroscopes with common rotor momentum magnitude $h_0>0$, let $g_i$ and $h_i$ be the perpendicular unit gimbal and spin axes at the current angle. Write $t_i=g_i\times h_i$ for the unit torque axis. For every unit $u\in\mathbb R^3$, with $p_i(u)=\sqrt{1-(u^\top g_i)^2}$, the summand in the projection deficit satisfies

$$
p_i(u)^2-(u^\top h_i)^2=(u^\top t_i)^2.
$$

It vanishes exactly when $u\perp t_i$, equivalently when $u^\top h_i=\pm p_i(u)$. This includes $u=\pm g_i$, where both signs give zero.

## Depends on

- [Projection deficit of a CMG cluster](cmg-projection-deficit.md)
- [Single-gimbal control moment gyroscope dynamics and torque Jacobian](../spacecraft-attitude-dynamics-and-control/single-gimbal-cmg-dynamics-and-torque-jacobian.md)

## Proof depends on

- [Parseval’s identity for a Hilbert basis](../../../../Analysis/hilbert-spaces/orthogonal-systems-and-general-orthogonal-series/parseval-for-a-hilbert-basis.md)

## Expansion

Check the sum of the three squared components in the gimbal frame and both implications of the vanishing criterion, including $p_i(u)=0$.

## Sources

The identity is derived here using the single-gimbal rotor conventions.
