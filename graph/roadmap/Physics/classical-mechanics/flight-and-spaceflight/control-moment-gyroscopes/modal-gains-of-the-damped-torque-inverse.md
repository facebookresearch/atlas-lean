# Modal gains of the damped torque inverse

Fix a configuration of $m\ge 3$ single-gimbal control moment gyroscopes with common
rotor momentum magnitude $h_0>0$. Let $t_i\in\mathbb R^3$ be the unit torque axis of
rotor $i$ and $C=h_0[t_1\;\cdots\;t_m]$ the real torque Jacobian.

Let $\sigma_1\ge\sigma_2\ge\sigma_3\ge 0$ be the three singular values of
$C^\top:\mathbb R^3\to\mathbb R^m$, counted with multiplicity and including zeros.
Choose any orthonormal basis $u_1,u_2,u_3$ of $\mathbb R^3$ satisfying
$CC^\top u_j=\sigma_j^2u_j$. For a command $\tau\in\mathbb R^3$ put $b_j=u_j^\top\tau$.

For every scalar $\lambda>0$, the matrix $CC^\top+\lambda I_3$ is invertible, where
$I_3$ is the identity matrix of size three. Define the gimbal rate $w$ and torque
residual $e$ by

$$
w=C^\top(CC^\top+\lambda I_3)^{-1}\tau,\qquad e=\tau-Cw.
$$

Then

$$
e=\sum_{j=1}^3\frac{\lambda b_j}{\sigma_j^2+\lambda}u_j,\qquad
\|w\|_2^2=\sum_{j=1}^3\frac{\sigma_j^2 b_j^2}{(\sigma_j^2+\lambda)^2}.
$$

A zero singular value contributes $b_j u_j$ to the residual and zero to the squared rate.

## Depends on

- [Single-gimbal control moment gyroscope dynamics and torque Jacobian](../spacecraft-attitude-dynamics-and-control/single-gimbal-cmg-dynamics-and-torque-jacobian.md)
- [Singular values of a linear map](../../../../LinearAlgebra/matrix-decompositions/singular-values-svd-and-polar-decomposition/singular-values/singular-values.md), for $C^\top$ with indices $0,1,2$ relabeled $1,2,3$.
- [Damped least-squares inverse kinematics near singularities](../../robot-kinematics/damped-least-squares-inverse-kinematics-near-singularities.md), with damping parameter $\sqrt{\lambda}$ in that convention.

## Proof depends on

- [Real singular value decomposition with nonincreasing singular values](../../../../LinearAlgebra/matrix-decompositions/singular-values-svd-and-polar-decomposition/singular-value-decomposition/singular-value-decomposition-theorem/exists-orthogonal-group-rectangular-diag.md)
- [Parseval’s identity for a Hilbert basis](../../../../Analysis/hilbert-spaces/orthogonal-systems-and-general-orthogonal-series/parseval-for-a-hilbert-basis.md)

## Expansion

Separate the inverse of the shifted matrix from the residual and squared-rate formulas.
Both formulas must include all three modes, even at a rank-deficient configuration.

## Sources

The modal formulas are derived here. The linked single-gimbal and damped least-squares
pages give the Jacobian and damping conventions. The underlying works are credited
only for those conventions (not read; unverified).
