# Simultaneous rate and residual damping limits

Fix a configuration of $m\ge 3$ single-gimbal control moment gyroscopes with common
rotor momentum magnitude $h_0>0$. For rotor $i$, let $g_i,h_i\in\mathbb R^3$ be its
perpendicular unit gimbal and spin axes, and let $t_i=g_i\times h_i$. Write
$C=h_0[t_1\;\cdots\;t_m]$ for the torque Jacobian. For a unit vector $u\in\mathbb R^3$
define the projection deficit and its minimum by

$$
D(u)=h_0^2\sum_{i=1}^m\bigl(1-(u^\top g_i)^2-(u^\top h_i)^2\bigr),\qquad
D_*=\min_{\|u\|_2=1}D(u).
$$

Let $\sigma_1\ge\sigma_2\ge\sigma_3\ge 0$ be the three singular values of $C^\top$,
including repeated and zero values. For a fixed $\lambda>0$ and each command
$\tau\in\mathbb R^3$, the gimbal rate and torque residual are

$$
w=C^\top(CC^\top+\lambda I_3)^{-1}\tau,\qquad e=\tau-Cw,
$$

where $I_3$ is the identity matrix of size three. Then $D_*=\sigma_3^2$ and

$$
\max_{\tau\ne 0}\frac{\|e\|_2}{\|\tau\|_2}=\frac{\lambda}{D_*+\lambda},\qquad
\|w\|_2\le\frac{\|\tau\|_2}{2\sqrt{\lambda}}.
$$

Given $K>0$ and $0\le\rho<1$, the bounds $\|w\|_2\le K\|\tau\|_2$ and
$\|e\|_2\le\rho\|\tau\|_2$ hold together for every command if and only if

$$
\max_{1\le j\le 3}\left(\frac{\sigma_j}{K}-\sigma_j^2\right)
\le\lambda\le\frac{\rho D_*}{1-\rho}.
$$

Only positive damping is allowed. When $D_*=0$, the residual retains the entire
component of $\tau$ in $\ker C^\top$ and no positive damping meets both limits.

## Depends on

- [Single-gimbal control moment gyroscope dynamics and torque Jacobian](../spacecraft-attitude-dynamics-and-control/single-gimbal-cmg-dynamics-and-torque-jacobian.md)
- [Projection deficit of a CMG cluster](cmg-projection-deficit.md)
- [Singular values of a linear map](../../../../LinearAlgebra/matrix-decompositions/singular-values-svd-and-polar-decomposition/singular-values/singular-values.md)
- [Damped least-squares inverse kinematics near singularities](../../robot-kinematics/damped-least-squares-inverse-kinematics-near-singularities.md), with damping parameter $\sqrt{\lambda}$ in that convention.

## Proof depends on

- [Modal gains of the damped torque inverse](modal-gains-of-the-damped-torque-inverse.md)
- [Projection deficit and the torque Jacobian](projection-deficit-and-torque-jacobian.md)
- [Attainable projection deficits of a CMG cluster](attainable-projection-deficits.md)
- [Parseval’s identity for a Hilbert basis](../../../../Analysis/hilbert-spaces/orthogonal-systems-and-general-orthogonal-series/parseval-for-a-hilbert-basis.md)

## Expansion

Distinguish the worst residual over commands from the uniform rate estimate. The
simultaneous criterion requires both directions and must cover the case $D_*=0$.

## Sources

The joint damping criterion is derived here. The linked single-gimbal and damped
least-squares pages give the Jacobian and damping conventions. The underlying works
are credited only for those conventions (not read; unverified).
