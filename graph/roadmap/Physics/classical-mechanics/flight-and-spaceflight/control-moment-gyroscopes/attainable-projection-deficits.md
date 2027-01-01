# Attainable projection deficits of a CMG cluster

Fix the gimbal angles of $m\ge 3$ single-gimbal control moment gyroscopes with common rotor momentum magnitude $h_0>0$. Write $C=h_0[t_1\;\cdots\;t_m]$ for the torque Jacobian with unit torque axes $t_i$. Let $\sigma_1\ge\sigma_2\ge\sigma_3\ge 0$ be the three singular values of $C^\top:\mathbb R^3\to\mathbb R^m$, counted with multiplicity and including zeros.

As the unit direction $u$ varies, the projection deficit $D(u)$ attains exactly the interval

$$
\{D(u):u\in\mathbb R^3,\ \|u\|_2=1\}=[\sigma_3^2,\sigma_1^2].
$$

In particular the minimum is $\sigma_3^2$, even if it is zero or the interval consists of one point.

## Depends on

- [Projection deficit of a CMG cluster](cmg-projection-deficit.md)
- [Single-gimbal control moment gyroscope dynamics and torque Jacobian](../spacecraft-attitude-dynamics-and-control/single-gimbal-cmg-dynamics-and-torque-jacobian.md)
- [Singular values of a linear map](../../../../LinearAlgebra/matrix-decompositions/singular-values-svd-and-polar-decomposition/singular-values/singular-values.md)

## Proof depends on

- [Projection deficit and the torque Jacobian](projection-deficit-and-torque-jacobian.md)
- [The norms attained on the unit sphere form the singular-value interval](../../../../LinearAlgebra/matrix-decompositions/singular-values-svd-and-polar-decomposition/image-norm-unit-sphere-eq-icc-singular-v.md)

## Expansion

Check both inclusions for the squared interval, including attainment at the endpoints when singular values coincide or vanish.

## Sources

The range is derived here using the single-gimbal Jacobian convention.
