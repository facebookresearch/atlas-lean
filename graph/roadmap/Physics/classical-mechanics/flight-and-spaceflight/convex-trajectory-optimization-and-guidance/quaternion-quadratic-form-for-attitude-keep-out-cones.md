# Homogeneous quaternion quadratic form for attitude keep-out cones

Under the active quaternion rotation $R(q)v = q v q^\star$, the attitude keep-out cone constraint $n_b^\top R(q)^\top n_s \le \cos\theta_{\mathrm{ko}}$ on $S^3$ is equivalent to the homogeneous quadratic inequality $q^\top M(n_b, n_s, \theta_{\mathrm{ko}}) q \le 0$ for an explicit symmetric $4\times 4$ matrix $M$.

Let $q = (q_0, q_v) \in S^3 \subset \mathbb{R} \times \mathbb{R}^3$ be a unit quaternion ($q^\top q = 1$) with active body-to-inertial rotation matrix $R(q) = (q_0^2 - \|q_v\|^2)I_3 + 2 q_v q_v^\top + 2 q_0 [q_v]_\times$. Fix unit vectors $n_b \in S^2$ (body-frame boresight) and $n_s \in S^2$ (inertial forbidden direction), and exclusion half-angle $\theta_{\mathrm{ko}} \in (0, \pi)$.

Define the symmetric $4 \times 4$ matrices

$$
A(n_b, n_s) = \begin{pmatrix} n_b^\top n_s & (n_b \times n_s)^\top \\ n_b \times n_s & n_b n_s^\top + n_s n_b^\top - (n_b^\top n_s) I_3 \end{pmatrix}, \qquad M(n_b, n_s, \theta_{\mathrm{ko}}) = A(n_b, n_s) - (\cos\theta_{\mathrm{ko}}) I_4.
$$

**Lemma (Quadratic quaternion keep-out representation).**
1. **Exact quadratic identity.** For every $q \in \mathbb{R}^4$,

$$
q^\top A(n_b, n_s) q = n_b^\top R(q)^\top n_s = n_s^\top R(q) n_b.
$$

2. **Keep-out equivalence and spectrum.** For every unit quaternion $q \in S^3$, the attitude keep-out constraint $n_s^\top R(q) n_b \le \cos\theta_{\mathrm{ko}}$ holds if and only if $q^\top M(n_b, n_s, \theta_{\mathrm{ko}}) q \le 0$. Moreover, $A(n_b, n_s)$ has eigenvalues $\{+1, +1, -1, -1\}$ (independent of $n_b, n_s \in S^2$), so $M(n_b, n_s, \theta_{\mathrm{ko}})$ has two strictly positive eigenvalues $1 - \cos\theta_{\mathrm{ko}} > 0$ and two strictly negative eigenvalues $-1 - \cos\theta_{\mathrm{ko}} < 0$, admitting a natural difference-of-convex decomposition $M = M_+ - M_-$ ($M_+, M_- \succeq 0$) for sequential convex programming.

**Proof.** Expanding $n_s^\top R(q) n_b$ using $R(q) n_b = (q_0^2 - \|q_v\|^2) n_b + 2(q_v^\top n_b) q_v + 2 q_0 (q_v \times n_b)$ gives

$$
n_s^\top R(q) n_b = (q_0^2 - q_v^\top q_v)(n_b^\top n_s) + 2(n_s^\top q_v)(n_b^\top q_v) + 2 q_0\, n_s^\top (q_v \times n_b).
$$

Using the scalar triple product identity $n_s^\top (q_v \times n_b) = q_v^\top (n_b \times n_s)$ and symmetrizing $2(n_s^\top q_v)(n_b^\top q_v) = q_v^\top (n_b n_s^\top + n_s n_b^\top) q_v$ yields $q^\top A(n_b, n_s) q$ identically. On $S^3$, $q^\top q = 1$, so $n_s^\top R(q) n_b - \cos\theta_{\mathrm{ko}} = q^\top (A - (\cos\theta_{\mathrm{ko}}) I_4) q$. Finally, choose unit quaternions $p_s, p_b \in S^3$ such that $R(p_s)^\top n_s = e_1$ and $R(p_b) e_1 = n_b$. The linear map $q \mapsto p_s \tilde q p_b^\star$ on $\mathbb{R}^4$ is an orthogonal transformation $U \in \mathrm{O}(4)$ satisfying $R(U\tilde q) = R(p_s) R(\tilde q) R(p_b)^\top$, so $(U\tilde q)^\top A(n_b, n_s)(U\tilde q) = n_s^\top R(p_s) R(\tilde q) R(p_b)^\top n_b = e_1^\top R(\tilde q) e_1 = \tilde q^\top A(e_1, e_1)\tilde q$. Hence $U^\top A(n_b, n_s) U = A(e_1, e_1) = \operatorname{diag}(1, 1, -1, -1)$, proving the spectrum $\{+1, +1, -1, -1\}$ and strict indefiniteness of $M$ for every $\theta_{\mathrm{ko}} \in (0, \pi)$.

## Depends on

- [Unit quaternions to SO(3)](../../../../Geometry/euclidean-geometry/isometries-and-symmetry/unit-quaternions-and-rotations-of-space/quaternion-rotation/unitary-hom-special-orthogonal-group.md)
- [Rot Matrix](../../../../Geometry/euclidean-geometry/isometries-and-symmetry/unit-quaternions-and-rotations-of-space/quaternion-rotation/rot-matrix.md)
- [Keep-out zone, docking corridor, and attitude keep-out cone constraints](nonconvex-keep-out-zone-and-docking-corridor-constraints.md)

## Proof depends on

- [Unit quaternions to SO(3)](../../../../Geometry/euclidean-geometry/isometries-and-symmetry/unit-quaternions-and-rotations-of-space/quaternion-rotation/unitary-hom-special-orthogonal-group.md)
- [Rot Matrix](../../../../Geometry/euclidean-geometry/isometries-and-symmetry/unit-quaternions-and-rotations-of-space/quaternion-rotation/rot-matrix.md)
- [Keep-out zone, docking corridor, and attitude keep-out cone constraints](nonconvex-keep-out-zone-and-docking-corridor-constraints.md)

## Sources

- Y. Kim and M. Mesbahi, *Quadratically constrained attitude control via semidefinite programming*, IEEE Transactions on Automatic Control 49(5) (2004), 731–735, [doi:10.1109/TAC.2004.825959](https://doi.org/10.1109/TAC.2004.825959), Section III (Quaternion quadratic form for pointing cones).
- Y. Kim, M. Mesbahi, G. Singh, and F. Y. Hadaegh, *On the convex parameterization of constrained spacecraft reorientation*, IEEE Transactions on Aerospace and Electronic Systems 46(3) (2010), 1097–1109, [doi:10.1109/TAES.2010.5545176](https://doi.org/10.1109/TAES.2010.5545176), Section II.B (Spectrum and DC decomposition of keep-out matrix).
