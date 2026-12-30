# Torque residual and gimbal-rate limits for damped CMG steering

At a fixed configuration of $m\ge 3$ single-gimbal control moment gyroscopes with common rotor momentum magnitude $h_0>0$, let $C\in\mathbb R^{3\times m}$ be the torque Jacobian. Write $D_*=\min_{\|u\|_2=1}D(u)$ for the minimum projection deficit. For a command $\tau\in\mathbb R^3$ and scalar damping $\lambda>0$, the gimbal rate $w$ and torque residual $e$ are well defined by

$$
w=C^\top(CC^\top+\lambda I_3)^{-1}\tau,\qquad e=\tau-Cw.
$$

Let $u_1,u_2,u_3$ be an orthonormal eigenbasis of $CC^\top$ with eigenvalues $\sigma_1^2\ge\sigma_2^2\ge\sigma_3^2$, where $\sigma_j\ge0$ are the singular values of $C^\top$. Put $b_j=u_j^\top\tau$. Then

$$
e=\sum_{j=1}^3\frac{\lambda b_j}{\sigma_j^2+\lambda}u_j,\qquad
\|w\|_2^2=\sum_{j=1}^3\frac{\sigma_j^2 b_j^2}{(\sigma_j^2+\lambda)^2}.
$$

In particular $\|e\|_2\le\lambda\|\tau\|_2/(D_*+\lambda)$ and $\|w\|_2\le\|\tau\|_2/(2\sqrt\lambda)$. For prescribed $K>0$ and $0\le\rho<1$, the bounds $\|w\|_2\le K\|\tau\|_2$ and $\|e\|_2\le\rho\|\tau\|_2$ hold together for every command if and only if

$$
\max_{1\le j\le 3}\left(\frac{\sigma_j}{K}-\sigma_j^2\right)
\le\lambda\le\frac{\rho}{1-\rho}D_*.
$$

Only positive damping is allowed. When $D_*=0$, no such damping meets both limits: the residual retains the entire command component in $\ker C^\top$.

## Depends on

- [Single-gimbal torque Jacobian](../spacecraft-attitude-dynamics-and-control/single-gimbal-cmg-dynamics-and-torque-jacobian.md)
- [Projection deficit of a CMG cluster](cmg-projection-deficit.md)
- [Singular values of a linear map](../../../../LinearAlgebra/matrix-decompositions/singular-values-svd-and-polar-decomposition/singular-values/singular-values.md)
- [Damped least-squares inverse with damping parameter $\sqrt\lambda$](../../robot-kinematics/damped-least-squares-inverse-kinematics-near-singularities.md)

## Proof depends on

- [Attainable projection deficits of a CMG cluster](attainable-projection-deficits.md)
- [Real singular value decomposition with nonincreasing singular values](../../../../LinearAlgebra/matrix-decompositions/singular-values-svd-and-polar-decomposition/singular-value-decomposition/singular-value-decomposition-theorem/exists-orthogonal-group-rectangular-diag.md)
- [Damped inverse and its uniform norm bound](../../robot-kinematics/damped-least-squares-inverse-kinematics-near-singularities.md)

## Expansion

- The torque residual and rate gains in the singular directions, including zero singular values.
- The feasible damping interval for simultaneous residual and rate limits.

## Sources

The torque Jacobian and damped inverse conventions are those of the linked ATLAS pages on single-gimbal dynamics and damped least squares. The joint damping criterion in terms of the projection deficit is derived here.
