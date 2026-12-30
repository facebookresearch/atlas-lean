# Zero projection deficit and singular directions of a CMG cluster

Fix the gimbal angles of $m\ge 3$ single-gimbal control moment gyroscopes with common rotor momentum magnitude $h_0>0$. For rotor $i$ let $g_i,h_i$ be the perpendicular unit gimbal and spin axes and $t_i=g_i\times h_i$ the unit torque axis. Write $C=h_0[t_1\;\cdots\;t_m]$ for the torque Jacobian.

For any unit $u\in\mathbb R^3$ let $D(u)$ be the projection deficit and $p_i(u)=\sqrt{1-(u^\top g_i)^2}$. The following conditions are equivalent.

- $D(u)=0$.
- The direction $u$ is orthogonal to every torque axis $t_i$.
- Each spin projection $u^\top h_i$ is extremal, equal to $+p_i(u)$ or $-p_i(u)$ with the sign chosen separately for each rotor. The two values coincide when $u=\pm g_i$.

The minimum of $D$ over unit vectors is zero exactly when $\operatorname{rank} C<3$. In that case its minimizers are precisely the unit vectors orthogonal to every torque axis, called the singular directions of the cluster.

## Depends on

- [Projection deficit of a CMG cluster](cmg-projection-deficit.md)
- [Single-gimbal control moment gyroscope dynamics and torque Jacobian](../spacecraft-attitude-dynamics-and-control/single-gimbal-cmg-dynamics-and-torque-jacobian.md)
- [Rank of a matrix](../../../../LinearAlgebra/matrix-algebra/rank-of-matrices-and-low-rank-factorizations/rank-of-a-matrix/rank.md)

## Proof depends on

- [Deficit in the squared projection of a rotor](squared-projection-deficit-of-a-rotor.md)
- [Extremal spin projections of a single-gimbal rotor](extremal-spin-projections.md)
- [Projection deficit and the torque Jacobian](projection-deficit-and-torque-jacobian.md)
- [Attainable projection deficits of a CMG cluster](attainable-projection-deficits.md)
- [Dimension of the orthogonal complement in a finite-dimensional real or complex inner product space](../../../../Analysis/hilbert-spaces/orthogonal-complement-dimension.md)

## Expansion

Check the simultaneous vanishing of all rotor terms, including axial coincidences. Relate the existence of a unit vector in the orthogonal complement of the column space to the rank condition and identify all minimizers when the minimum is zero.

## Sources

The criterion is derived here using the single-gimbal rotor and Jacobian conventions.
