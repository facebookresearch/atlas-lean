# Finite-horizon time-varying LQR trajectory tracking

Linearizing nonlinear robot dynamics along a finite-horizon reference trajectory yields a time-varying linear system $\delta\dot x = A(t)\delta x + B(t)\delta u$ whose quadratic tracking problem is uniquely solved by the backward differential Riccati equation on $[0, T]$ with symmetric positive-semidefinite cost-to-go $P(t)$.

Fix a horizon $T > 0$, continuous matrix functions $A : [0, T] \to \mathbb{R}^{n \times n}$, $B : [0, T] \to \mathbb{R}^{n \times m}$, $Q : [0, T] \to \mathbb{R}^{n \times n}$ symmetric positive semidefinite, $R : [0, T] \to \mathbb{R}^{m \times m}$ symmetric uniformly positive definite ($R(t) \succeq r_0 I_m$ with $r_0 > 0$), and symmetric $Q_T \succeq 0$. For an initial perturbation $\delta x_0 \in \mathbb{R}^n$ and continuous control $\delta u : [0, T] \to \mathbb{R}^m$ driving $\delta\dot x = A(t)\delta x + B(t)\delta u$, $\delta x(0) = \delta x_0$, minimize

$$
J(\delta u) = \frac{1}{2}\delta x(T)^\top Q_T \delta x(T) + \frac{1}{2}\int_0^T \big(\delta x(t)^\top Q(t)\delta x(t) + \delta u(t)^\top R(t)\delta u(t)\big)\,dt.
$$

**Theorem (Finite-horizon TVLQR).**

1. **Global Riccati solution.** The backward **differential Riccati equation (DRE)**

    $$
    -\dot P(t) = A(t)^\top P(t) + P(t) A(t) - P(t) B(t) R(t)^{-1} B(t)^\top P(t) + Q(t), \qquad P(T) = Q_T,
    $$

    admits a unique $C^1$ solution $P : [0, T] \to \mathbb{R}^{n \times n}$ on the entire interval $[0, T]$ (with no finite escape time), and $P(t)$ is symmetric positive semidefinite for every $t \in [0, T]$.

2. **Exact cost completion and optimal time-varying feedback.** Setting $K(t) = R(t)^{-1} B(t)^\top P(t)$, every continuous control $\delta u$ satisfies

    $$
    J(\delta u) = \frac{1}{2}\delta x_0^\top P(0)\delta x_0 + \frac{1}{2}\int_0^T \big(\delta u(t) + K(t)\delta x(t)\big)^\top R(t)\big(\delta u(t) + K(t)\delta x(t)\big)\,dt.
    $$

    Consequently, the unique optimal control is the time-varying linear state feedback $\delta u^\star(t) = -K(t)\delta x(t)$ with optimal cost $\frac{1}{2}\delta x_0^\top P(0)\delta x_0$.

**Proof.** Local existence and uniqueness of a symmetric solution $P(t)$ backward from $t = T$ follow from local Lipschitz continuity of the quadratic right-hand side. On any backward existence interval $[t_1, T]$ and any starting time $t \in [t_1, T]$ with state $\delta x(t) = \xi$, differentiating $\frac{1}{2}\delta x^\top P \delta x$ along $\delta\dot x = A\delta x + B\delta u$ on $[t, T]$ and completing the square in $\delta u$ using $R \succ 0$ expresses the cost-to-go on $[t, T]$ as $\frac{1}{2}\xi^\top P(t)\xi$ plus a nonnegative quadratic integral. Evaluating this identity at $\delta u \equiv -K\delta x$ shows $P(t) \succeq 0$, while evaluating at $\delta u \equiv 0$ yields $P(t) \preceq \bar P(t)$ (where $\bar P$ solves the linear backward Lyapunov ODE $-\dot{\bar P} = A^\top\bar P + \bar P A + Q$, $\bar P(T) = Q_T$). This a priori bound rules out finite-time escape and extends $P(t)$ uniquely to all of $[0, T]$. Setting $t = 0$ gives part 2, where $R(t) \succ 0$ forces $\delta u^\star(t) = -K(t)\delta x(t)$ uniquely.

## Depends on

- [First variation and sufficiency for the finite-horizon linear-quadratic problem](../../../Analysis/control-theory/linear-quadratic-control/first-variation-and-sufficiency-for-the-finite-horizon-linear-quadratic-problem.md)

## Proof depends on

- [First variation and sufficiency for the finite-horizon linear-quadratic problem](../../../Analysis/control-theory/linear-quadratic-control/first-variation-and-sufficiency-for-the-finite-horizon-linear-quadratic-problem.md)
- [Solutions of locally Lipschitz ODEs that leave every compact set](../../../Analysis/ordinary-differential-equations/existence-and-uniqueness-of-solutions/maximal-solutions-and-global-existence/ode-maximal-solution-exit-compact.md)

## Background

- [Infinite-horizon linear-quadratic control and the algebraic Riccati equation](../../../Analysis/control-theory/linear-quadratic-control/infinite-horizon-linear-quadratic-control-and-the-algebraic-riccati-equation.md): stationary infinite-horizon LQR limit.

## Sources

- E. D. Sontag, *Mathematical Control Theory: Deterministic Finite Dimensional Systems*, 2nd ed., Springer, 1998, [doi:10.1007/978-1-4612-0577-7](https://doi.org/10.1007/978-1-4612-0577-7), Chapter 8, Finite-horizon linear-quadratic optimal control and the differential Riccati equation.
