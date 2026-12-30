# Projection deficit and singular directions of a CMG cluster

Fix a cluster of $m\ge 3$ single-gimbal control moment gyroscopes (CMGs) of common rotor momentum magnitude $h_0>0$. At gimbal angles $\delta$ write $g_i$ for the fixed unit gimbal axes, $h_i=\hat h_i(\delta_i)$ for the unit spin axes and $t_i=g_i\times h_i$ for the unit torque axes, with $g_i\perp h_i$. Put $C=h_0[t_1\;\cdots\;t_m]$. Let $\sigma_1\ge\sigma_2\ge\sigma_3\ge 0$ be the three singular values of $C^\top:\mathbb R^3\to\mathbb R^m$, including zeros.

For a unit vector $u\in\mathbb R^3$ put $p_i(u)=\sqrt{1-(u^\top g_i)^2}$. The largest absolute projection of $\hat h_i(\varphi)$ onto $u$ over all gimbal angles $\varphi$ is $p_i(u)$. The **projection deficit**

$$
D(u)=h_0^2\sum_{i=1}^m\bigl(p_i(u)^2-(u^\top h_i)^2\bigr)
$$

satisfies

$$
D(u)=\|C^\top u\|_2^2,\qquad
\{D(u):\|u\|_2=1\}=[\sigma_3^2,\sigma_1^2].
$$

For each $i$, the corresponding summand vanishes exactly when $u\perp t_i$, equivalently when $u^\top h_i=\pm p_i(u)$. If $u=\pm g_i$, both signs give zero and every angle attains it. The minimum deficit is zero exactly when $\operatorname{rank} C<3$; in that case its minimizers are precisely the unit vectors orthogonal to every torque axis.

## Depends on

- [Single-gimbal rotor geometry and torque Jacobian](../spacecraft-attitude-dynamics-and-control/single-gimbal-cmg-dynamics-and-torque-jacobian.md)
- [Singular values of a linear map](../../../../LinearAlgebra/matrix-decompositions/singular-values-svd-and-polar-decomposition/singular-values/singular-values.md)
- [Rank of a matrix](../../../../LinearAlgebra/matrix-algebra/rank-of-matrices-and-low-rank-factorizations/rank-of-a-matrix/rank.md)

## Proof depends on

- [Orthonormal gimbal, spin and torque axes](../spacecraft-attitude-dynamics-and-control/single-gimbal-cmg-dynamics-and-torque-jacobian.md)
- [Cauchy–Schwarz inequality](../../../../Analysis/hilbert-spaces/inner-product-spaces-and-their-completions/cauchy-schwarz.md)
- [Singular-value interval of norms on the unit sphere](../../../../LinearAlgebra/matrix-decompositions/singular-values-svd-and-polar-decomposition/image-norm-unit-sphere-eq-icc-singular-v.md)
- [Dimension of the orthogonal complement](../../../../Analysis/hilbert-spaces/orthogonal-complement-dimension.md)

## Expansion

- The squared projection deficit identity for a rotor, including axial directions.
- The attainable deficit interval and its zero-level set for a cluster.

## Sources

The rotor and Jacobian conventions are those of the linked ATLAS page on single-gimbal dynamics. The projection deficit formula and its range are derived here.
