# Reaction-wheel momentum envelope and null-space momentum redistribution

For a redundant array of $m \ge 4$ reaction wheels with $\operatorname{rank}(A_w) = 3$ and symmetric limits $|h_{w,i}| \le h_{\max}$, the attainable angular momentum envelope is a centrally symmetric convex zonotope in $\mathbb{R}^3$, and internal torques $\tau_w \in \ker(A_w)$ redistribute wheel momenta with zero spacecraft torque.

Let $A_w = [a_1 \;\cdots\; a_m] \in \mathbb{R}^{3 \times m}$ ($m \ge 3$) be the spin-axis matrix of a reaction-wheel array with $\operatorname{rank}(A_w) = 3$, and suppose each wheel has individual angular momentum capacity $|h_{w,i}| \le h_{\max,i}$ ($h_{\max,i} > 0$) and torque capacity $|\tau_{w,i}| \le \tau_{\max,i}$ ($\tau_{\max,i} > 0$). Define the box $\mathcal{B}_h = \prod_{i=1}^m [-h_{\max,i}, h_{\max,i}] \subset \mathbb{R}^m$ and the **attainable momentum envelope**

$$
\mathcal{H} = A_w \mathcal{B}_h = \left\{\sum_{i=1}^m h_{w,i} a_i : |h_{w,i}| \le h_{\max,i}\right\} \subset \mathbb{R}^3.
$$

**Theorem (Momentum zonotope and null-space steering).**
1. **Convex zonotope geometry.** $\mathcal{H}$ is a compact, centrally symmetric convex polytope (zonotope) with nonempty interior containing $0 \in \operatorname{int}(\mathcal{H})$. Its support function in any unit direction $u \in S^2$ is

$$
\sigma_{\mathcal{H}}(u) = \max_{h \in \mathcal{H}} u^\top h = \sum_{i=1}^m h_{\max,i}\,|u^\top a_i| > 0,
$$

and the largest inscribed momentum sphere has radius $r_{\mathrm{ins}} = \min_{u \in S^2} \sum_{i=1}^m h_{\max,i}|u^\top a_i| > 0$ (attained on the normal vectors of the facets of $\mathcal{H}$, which are cross products $a_j \times a_k$ of linearly independent axis pairs).
2. **Null-space redistribution and $\ell_2$/$\ell_\infty$ allocation.** When $m \ge 4$, the null space $\ker(A_w)$ has dimension $m - 3 \ge 1$. Every torque command decomposition

$$
\tau_w = A_w^+ \tau_{\mathrm{cmd}} + \tau_{\mathrm{null}}, \qquad A_w^+ = A_w^\top (A_w A_w^\top)^{-1}, \qquad \tau_{\mathrm{null}} \in \ker(A_w),
$$

produces the exact desired net reaction torque $-A_w \tau_w = -\tau_{\mathrm{cmd}}$ on the spacecraft while allowing $\tau_{\mathrm{null}}$ to minimize $\max_i |h_{w,i}|/h_{\max,i}$ (preventing premature individual-wheel saturation inside $\mathcal{H}$). Moreover, for any net momentum $h \in \operatorname{int}(\mathcal{H})$, the $\ell_\infty$-optimal allocation solves a linear program and stays strictly inside $\mathcal{B}_h$, whereas the Moore–Penrose allocation $A_w^+ h$ can saturate one wheel before $h$ reaches $\partial\mathcal{H}$.

**Proof.** As the linear image of the compact, centrally symmetric hyperrectangle $\mathcal{B}_h$ under a surjective map $A_w : \mathbb{R}^m \to \mathbb{R}^3$, $\mathcal{H}$ is a compact centrally symmetric zonotope with $0 \in \operatorname{int}(\mathcal{H})$. Maximizing $u^\top A_w h_w = \sum_i (u^\top a_i) h_{w,i}$ over $|h_{w,i}| \le h_{\max,i}$ attains its exact maximum at $h_{w,i} = h_{\max,i}\operatorname{sgn}(u^\top a_i)$, giving $\sigma_{\mathcal{H}}(u) = \sum_i h_{\max,i}|u^\top a_i|$; since $\operatorname{rank}(A_w) = 3$, no unit vector $u$ is orthogonal to all $a_i$, so $\sigma_{\mathcal{H}}(u) > 0$ on compact $S^2$ and $r_{\mathrm{ins}} > 0$. For part 2, $\operatorname{rank}(A_w) = 3$ ensures $A_w A_w^\top \succ 0$ is invertible, $A_w A_w^+ = I_3$, and $\dim\ker(A_w) = m - 3$. Since $A_w \tau_{\mathrm{null}} = 0$, adding $\tau_{\mathrm{null}}$ leaves the net spacecraft torque $-A_w \tau_w$ invariant while translating $h_w$ along $\ker(A_w)$.

## Depends on

- [A nonzero constant wheel command saturates the momentum in finite time](../spacecraft-attitude-and-reaction-wheels/const-command-momentum-limit.md)
- [Three-dimensional spacecraft attitude dynamics with a multi-wheel reaction-wheel array](multi-wheel-reaction-wheel-spacecraft-dynamics.md)

## Proof depends on

- [Three-dimensional spacecraft attitude dynamics with a multi-wheel reaction-wheel array](multi-wheel-reaction-wheel-spacecraft-dynamics.md)

## Sources

- F. L. Markley, R. G. Reynolds, F. X. Liu, and K. L. Lebsock, *Maximum torque and momentum envelopes for reaction-wheel arrays*, Journal of Guidance, Control, and Dynamics 33(5) (2010), 1606–1614, [doi:10.2514/1.47225](https://doi.org/10.2514/1.47225), Sections II–III (Zonotope momentum envelope and L-infinity allocation).
- F. L. Markley and J. L. Crassidis, *Fundamentals of Spacecraft Attitude Determination and Control*, Springer, 2014, [doi:10.1007/978-1-4939-0802-8](https://doi.org/10.1007/978-1-4939-0802-8), Section 7.4.1 (Reaction wheel allocation and momentum envelopes).
