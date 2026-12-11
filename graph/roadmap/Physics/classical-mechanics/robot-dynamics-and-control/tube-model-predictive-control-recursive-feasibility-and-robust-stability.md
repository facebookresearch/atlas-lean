# Tube model predictive control: recursive feasibility and robust stability

Pairing a nominal finite-horizon MPC controller on tightened constraints $(\bar{\mathbb{X}}, \bar{\mathbb{U}})$ with an ancillary error-feedback law $u_k = \bar u_k^\star + K(x_k - \bar x_k^\star)$ around an RPI error tube $Z$ guarantees recursive feasibility, hard constraint satisfaction under all disturbances $w_k \in W$, and robust exponential convergence to $Z$.

Consider the disturbed linear system $x_{k+1} = A x_k + B u_k + w_k$ ($w_k \in W$ compact convex containing $0$) with closed convex constraints $\mathbb{X}, \mathbb{U}$ containing $0$, a Schur-stabilizing ancillary gain $K$ ($A_K = A + B K$), a compact convex RPI set $Z$ with $Z \subset \operatorname{int}(\mathbb{X})$ and $K Z \subset \operatorname{int}(\mathbb{U})$, tightened constraints $\bar{\mathbb{X}} = \mathbb{X} \ominus Z$ and $\bar{\mathbb{U}} = \mathbb{U} \ominus K Z$, and stage cost $\ell(\bar x, \bar u) = \bar x^\top Q \bar x + \bar u^\top R \bar u$ ($Q, R \succ 0$). Fix nominal terminal ingredients $(\bar{\mathbb{X}}_f, V_f, \kappa_f)$ satisfying the nominal MPC stability conditions on $(\bar{\mathbb{X}}, \bar{\mathbb{U}})$: $\bar{\mathbb{X}}_f \subseteq \bar{\mathbb{X}}$ is closed convex containing $0$, $\kappa_f(\bar x) \in \bar{\mathbb{U}}$ and $A\bar x + B\kappa_f(\bar x) \in \bar{\mathbb{X}}_f$ for all $\bar x \in \bar{\mathbb{X}}_f$, and $V_f$ is a nonnegative quadratic terminal cost on $\bar{\mathbb{X}}_f$ obeying

$$
V_f\big(A\bar x + B\kappa_f(\bar x)\big) - V_f(\bar x) \le -\ell\big(\bar x,\, \kappa_f(\bar x)\big).
$$

For nominal horizon $N \ge 1$, define the nominal cost

$$
J_N(\bar x_0, \bar{\mathbf{u}}) = \sum_{i=0}^{N-1} \ell(\bar x_i, \bar u_i) + V_f(\bar x_N)
$$

along $\bar x_{i+1} = A\bar x_i + B\bar u_i$, and let $\bar{\mathbb{X}}_N \subseteq \bar{\mathbb{X}}$ be the set of nominal initial states $\bar x_0$ admitting a feasible sequence $\bar{\mathbf{u}} = (\bar u_0, \dots, \bar u_{N-1})$ with $\bar x_i \in \bar{\mathbb{X}}$, $\bar u_i \in \bar{\mathbb{U}}$, and $\bar x_N \in \bar{\mathbb{X}}_f$. At state $x_k$, **Tube MPC** minimizes $J_N(\bar x_0, \bar{\mathbf{u}})$ over $(\bar x_0, \bar{\mathbf{u}})$ subject to $x_k \in \bar x_0 \oplus Z$ and the nominal constraints, then applies $u_k = \bar u_0^\star + K(x_k - \bar x_0^\star)$.

**Theorem (Mayne–Seron–Raković, 2005).** For every initial state $x_0$ in the feasible tube domain $\mathbb{X}_N = \bar{\mathbb{X}}_N \oplus Z$ and every disturbance sequence $(w_k)_{k \ge 0}$ in $W$:

1. **Recursive feasibility and hard constraint satisfaction.** The Tube MPC optimization problem remains feasible at every step $k \ge 0$, and the closed-loop trajectory satisfies $x_k \in \mathbb{X}$ and $u_k \in \mathbb{U}$ for all $k \ge 0$.

2. **Robust exponential stability of the tube $Z$.** The optimal nominal value $V_N^\star(x_k)$ decreases monotonically along disturbed trajectories,

    $$
    V_N^\star(x_{k+1}) \le V_N^\star(x_k) - \ell\big(\bar x_0^\star(x_k),\, \bar u_0^\star(x_k)\big),
    $$

    and the RPI set $Z$ is robustly exponentially stable for the closed-loop system on $\mathbb{X}_N$.

## Expansion

A modular breakdown into self-contained concept pages requires:

1. **Tube invariance propagation lemma.** Prove that if $x_k - \bar x_0^\star \in Z$ and $u_k = \bar u_0^\star + K(x_k - \bar x_0^\star)$, then the one-step error obeys

    $$
    x_{k+1} - (A\bar x_0^\star + B\bar u_0^\star) = A_K(x_k - \bar x_0^\star) + w_k \in A_K Z \oplus W \subseteq Z.
    $$

2. **Shifted warm-start feasibility and value decrease.** Using the tube propagation lemma and nominal terminal invariance, show that the shifted nominal pair with terminal input $\kappa_f(\bar x_N^\star)$ is feasible at $x_{k+1}$ and yields the strict stage-cost decrease $V_N^\star(x_{k+1}) \le V_N^\star(x_k) - \ell_0^\star$.

3. **Distance-to-$Z$ quadratic sandwich and exponential convergence.** Establish quadratic bounds $c_1 d(x, Z)^2 \le V_N^\star(x) \le c_2 d(x, Z)^2$ on $\mathbb{X}_N$ (for compact polytopic/bounded domains) and deduce exponential convergence $\operatorname{dist}(x_k, Z) \to 0$ (Mayne–Seron–Raković 2005).

## Depends on

- [Robust positively invariant sets and error tubes for linear systems](robust-positively-invariant-sets-and-error-tubes.md)
- [Value decrease, recursive feasibility and stability of nominal model predictive control](../../../Analysis/control-theory/optimal-robust-and-adaptive-control/model-predictive-control/value-decrease-recursive-feasibility-and-stability-of-nominal-mpc.md)

## Proof depends on

- [Robust positively invariant sets and error tubes for linear systems](robust-positively-invariant-sets-and-error-tubes.md)
- [Value decrease, recursive feasibility and stability of nominal model predictive control](../../../Analysis/control-theory/optimal-robust-and-adaptive-control/model-predictive-control/value-decrease-recursive-feasibility-and-stability-of-nominal-mpc.md)

## Sources

- D. Q. Mayne, M. M. Seron, and S. V. Raković, *Robust Model Predictive Control of Constrained Linear Systems with Bounded Disturbances*, Automatica 41(2) (2005), 219–224, [doi:10.1016/j.automatica.2004.08.019](https://doi.org/10.1016/j.automatica.2004.08.019), tube MPC recursive feasibility and robust exponential stability of $Z$.
