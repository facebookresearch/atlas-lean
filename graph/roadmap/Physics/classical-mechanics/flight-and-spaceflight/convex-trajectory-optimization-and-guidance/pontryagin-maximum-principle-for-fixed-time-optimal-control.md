# Pontryagin maximum principle for fixed-time optimal control

Along any optimal trajectory $(x^\star, u^\star)$ of a fixed-time Bolza optimal control problem with compact control set $U \subset \mathbb{R}^m$, there exists a nontrivial costate pair $(\lambda_0, \lambda(\cdot))$ maximizing the control Hamiltonian pointwise almost everywhere and satisfying the adjoint ODE and transversality conditions.

Consider the fixed-time Bolza optimal control problem on $[t_0, t_f]$ ($t_0 < t_f$): minimize

$$
J(x, u) = \varphi(x(t_f)) + \int_{t_0}^{t_f} L(t, x(t), u(t))\,dt
$$

over measurable control functions $u : [t_0, t_f] \to U$ (with $U \subset \mathbb{R}^m$ nonempty and compact) and absolutely continuous state trajectories $x : [t_0, t_f] \to \mathbb{R}^n$ obeying $\dot x(t) = f(t, x(t), u(t))$ a.e., $x(t_0) = x_0$, and terminal manifold constraint $g(x(t_f)) = 0$ ($g : \mathbb{R}^n \to \mathbb{R}^q$ of class $C^1$ with full row-rank Jacobian at $x^\star(t_f)$). Assume $f$, $L$, and $\varphi$ are continuous in $(t, x, u)$ and continuously differentiable in $x$. Define the **control Hamiltonian**

$$
H(t, x, u, \lambda, \lambda_0) = \lambda^\top f(t, x, u) + \lambda_0 L(t, x, u).
$$

**Theorem (Pontryagin maximum principle, fixed-time form).** If $(x^\star, u^\star)$ is a strong local minimizer, then there exist a scalar $\lambda_0 \le 0$ (normalizable to $\lambda_0 \in \{0, -1\}$), an absolutely continuous **costate (adjoint)** trajectory $\lambda : [t_0, t_f] \to \mathbb{R}^n$, and a multiplier $\nu \in \mathbb{R}^q$ such that:
1. **Nontriviality.** $(\lambda_0, \lambda(t)) \neq (0, 0)$ for all $t \in [t_0, t_f]$.
2. **Adjoint equation.** $\dot\lambda(t) = -\nabla_x H(t, x^\star(t), u^\star(t), \lambda(t), \lambda_0)$ for almost every $t \in [t_0, t_f]$.
3. **Pointwise Hamiltonian maximization.** For almost every $t \in [t_0, t_f]$,

$$
H\bigl(t, x^\star(t), u^\star(t), \lambda(t), \lambda_0\bigr) = \max_{u \in U} H\bigl(t, x^\star(t), u, \lambda(t), \lambda_0\bigr).
$$

4. **Transversality.** $\lambda(t_f) = \lambda_0 \nabla \varphi(x^\star(t_f)) + Dg(x^\star(t_f))^\top \nu$. An extremal with $\lambda_0 = -1$ is called **normal**; one with $\lambda_0 = 0$ is **abnormal**.

## Expansion

Decomposing the Pontryagin maximum principle into verifiable building blocks requires:

1. **Needle variations and variational ODE.** Construct multi-point McShane needle perturbations of $u^\star$ on Lebesgue points of $[t_0, t_f]$ and prove Fréchet differentiability of the perturbed endpoint $(x(t_f), J)$ with respect to needle widths via the linearized state-transition matrix.
2. **Conical approximation and convex separation.** Show that the attainable cone of first-order needle variations at $(x^\star(t_f), J^\star)$ is convex and separable from the open improving-cost ray $(0, -\infty)$ by a nonzero supporting functional $(\nu, \lambda_0)$ via Hahn–Banach / Brouwer fixed-point separation.
3. **Adjoint propagation and Hamiltonian maximization.** Pull the terminal covector back along the adjoint ODE $\dot\lambda = -(\partial_x f)^\top \lambda - \lambda_0 \nabla_x L$ to obtain pointwise maximization of $H$ at every Lebesgue point.

## Depends on

- [Karush–Kuhn–Tucker conditions with mixed constraints under LICQ](../../../../Analysis/convex-analysis-and-variations/optimality-conditions-duality-and-subdifferentials/first-order-conditions-for-convexity/karush-kuhn-tucker-mixed.md)

## Proof depends on

- [Karush–Kuhn–Tucker conditions with mixed constraints under LICQ](../../../../Analysis/convex-analysis-and-variations/optimality-conditions-duality-and-subdifferentials/first-order-conditions-for-convexity/karush-kuhn-tucker-mixed.md)

## Background

- [Primer-vector conditions for minimum-fuel bounded-thrust transfer](../../../../Analysis/control-theory/optimal-robust-and-adaptive-control/minimum-fuel-space-trajectories/primer-vector-conditions-for-minimum-fuel-bounded-thrust-transfer.md): specialization to variable-mass minimum-fuel spacecraft transfers in smooth gravity fields

## Sources

- L. S. Pontryagin, V. G. Boltyanskii, R. V. Gamkrelidze, and E. F. Mishchenko, *The Mathematical Theory of Optimal Processes*, Interscience Publishers, 1962, Chapters 1–2, Theorem 1–3.
- D. Liberzon, *Calculus of Variations and Optimal Control Theory: A Concise Introduction*, Princeton University Press, 2012, [doi:10.2307/j.ctvcm4g0s](https://doi.org/10.2307/j.ctvcm4g0s), Chapter 4, Section 4.1 (Pontryagin maximum principle with endpoint constraints).
