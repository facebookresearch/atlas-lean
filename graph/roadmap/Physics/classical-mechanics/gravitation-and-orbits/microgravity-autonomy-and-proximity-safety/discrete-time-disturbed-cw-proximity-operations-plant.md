# Discrete-time disturbed Clohessy–Wiltshire proximity-operations plant

Exact zero-order-hold discretization of the forced Clohessy–Wiltshire equations with sampling period $\Delta t > 0$ yields the discrete-time linear plant $X_{k+1} = A_d X_k + B_d u_k$ with bounded thruster inputs $u_k \in \mathbb{U}$. The disturbed plant $X_{k+1} = A_d X_k + B_d u_k + w_k$ adds, by assumption, a disturbance $w_k$ in a compact set $W$.

Consider a chaser spacecraft executing proximity operations near a circular-orbit target of mean motion $n > 0$ under piecewise-constant thruster acceleration $u(t) = u_k \in \mathbb{U} \subset \mathbb{R}^3$ on each sampling interval $[k\Delta t, (k+1)\Delta t)$ with fixed sampling step $\Delta t > 0$. Let $X_k = (x_k, y_k, z_k, \dot x_k, \dot y_k, \dot z_k)^\top \in \mathbb{R}^6$ be the LVLH relative state at epoch $t_k = k\Delta t$.

Integrating the forced Clohessy–Wiltshire system $\dot X = A_{\mathrm{CW}} X + B_{\mathrm{CW}} u$ ($B_{\mathrm{CW}} = [0_{3\times 3};\; I_3]$) over $[0, \Delta t]$ using the closed-form CW state-transition matrix $\Phi(t) = e^{A_{\mathrm{CW}} t}$ yields the **exact zero-order-hold discrete-time CW plant** $X_{k+1} = A_d X_k + B_d u_k$. The **disturbed plant** adds a bounded disturbance $w_k \in W \subset \mathbb{R}^6$ by assumption; it does not come from the integration:

$$
X_{k+1} = A_d X_k + B_d u_k + w_k, \qquad A_d = \Phi(\Delta t), \qquad B_d = \int_0^{\Delta t} \Phi(s) B_{\mathrm{CW}}\,ds.
$$

Here $\mathbb{U} \subset \mathbb{R}^3$ is a compact convex thruster constraint set containing $0$ (such as a Euclidean thrust ball $\|u\|_2 \le u_{\max}$ or thruster-axis box $\|u\|_\infty \le u_{\max}$), and $W \subset \mathbb{R}^6$ is a compact convex additive disturbance set containing $0$.

## Depends on

- [Closed-form Clohessy–Wiltshire state-transition matrix](../relative-orbital-mechanics-and-rendezvous/clohessy-wiltshire-state-transition-matrix.md)

## Proof depends on

- [Closed-form Clohessy–Wiltshire state-transition matrix](../relative-orbital-mechanics-and-rendezvous/clohessy-wiltshire-state-transition-matrix.md)

## Background

- [Second-order cone program transcription of convexified spacecraft guidance](../../flight-and-spaceflight/convex-trajectory-optimization-and-guidance/socp-transcription-of-convexified-spacecraft-guidance.md): zero-order-hold linear spacecraft guidance discretization
- [Robust positively invariant sets and error tubes for linear systems](../../robot-dynamics-and-control/robust-positively-invariant-sets-and-error-tubes.md): error-tube construction for disturbed discrete linear plants

## Sources

- L. Breger and J. P. How, *Safe trajectories for autonomous rendezvous of spacecraft*, Journal of Guidance, Control, and Dynamics 31(5) (2008), 1478–1489, [doi:10.2514/1.29590](https://doi.org/10.2514/1.29590), Section II (Discrete-time CW proximity-operations model).
- A. Weiss, M. Baldwin, R. S. Erwin, and I. Kolmanovsky, *Model predictive control for spacecraft rendezvous and docking: strategies for handling constraints and case studies*, IEEE Transactions on Control Systems Technology 23(4) (2015), 1638–1647, [doi:10.1109/TCST.2014.2379639](https://doi.org/10.1109/TCST.2014.2379639), Section II.
