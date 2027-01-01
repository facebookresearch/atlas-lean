# Primer-vector optimality and impulse-count bound for linear CW rendezvous

For fixed-time impulsive minimum-fuel rendezvous in the linear Clohessy–Wiltshire model, an optimal maneuver exists using at most six impulses in three dimensions (at most four in-plane), and every optimal impulsive sequence has a primer vector satisfying Lawden's magnitude bound $\|p(t)\|_2 \le 1$.

Consider minimizing total impulsive velocity change $\Delta v_{\mathrm{tot}} = \sum_{j=1}^M \|\Delta v_j\|_2$ over finite impulsive schedules $\{(t_j, \Delta v_j)\}_{j=1}^M$ ($0 \le t_1 < \dots < t_M \le T$, $T > 0$) steering the Clohessy–Wiltshire system $\dot X = A_{\mathrm{CW}} X + B u$ from $X(0) = X_0$ to $X(T) = X_f$. Define the **primer vector** $p(t) = B^\top \Phi(T, t)^\top \lambda_f \in \mathbb{R}^3$ associated with an adjoint vector $\lambda_f \in \mathbb{R}^6$, where $\Phi(T, t) = \Phi(T - t)$.

**Theorem (Neustadt–Prussing impulsive CW optimality).**

1. **Existence and impulse-count bound (Neustadt 1964, Theorem 2; Prussing 1970).** For every transfer duration $T > 0$ and any $(X_0, X_f) \in \mathbb{R}^{12}$, there exists a globally fuel-optimal impulsive trajectory using at most $M \le 6$ impulses in three dimensions (and at most $M \le 4$ impulses for coplanar in-plane rendezvous).
2. **Lawden necessary and sufficient conditions (Prussing 1970, Section 2).** An admissible impulsive schedule $\{(t_j, \Delta v_j)\}_{j=1}^M$ is **globally optimal** if and only if there exists a primer vector $p(t) = B^\top \Phi(T - t)^\top \lambda_f$ such that:
    - $\|p(t)\|_2 \le 1$ for all $t \in [0, T]$;
    - at every impulse time $t_j$ with $\Delta v_j \neq 0$, $\|p(t_j)\|_2 = 1$ and $\Delta v_j = \|\Delta v_j\|_2\,p(t_j)$;
    - at every interior impulse time $t_j \in (0, T)$ with $\Delta v_j \neq 0$, $\frac{d}{dt}\|p(t)\|_2\big|_{t = t_j} = p(t_j)^\top \dot p(t_j) = 0$.
3. **Suboptimality of two-impulse transfers.** Consider a transfer with nonzero impulses $\Delta v_1$ at $t = 0$ and $\Delta v_2$ at $t = T$, and assume that the endpoint map is regular: the position–velocity block $\Phi_{rv}(T)$ of $\Phi(T)$ is invertible. Then $\lambda_f$ is determined by the normalization $p(0) = \Delta v_1 / \|\Delta v_1\|_2$, $p(T) = \Delta v_2 / \|\Delta v_2\|_2$; the following claims are about this primer vector, not about an arbitrary scaled adjoint. Whenever $\|p(t_m)\|_2 > 1$ at an interior time $t_m \in (0, T)$, inserting a small midcourse impulse aligned with $p(t_m)$, with the two endpoint impulses adjusted to keep $X(0) = X_0$ and $X(T) = X_f$, strictly reduces total $\Delta v$; likewise, a positive initial slope $\frac{d}{dt}\|p\|_2\big|_{t=0} > 0$ (or negative terminal slope $\frac{d}{dt}\|p\|_2\big|_{t=T} < 0$) shows that introducing an initial (or terminal) coast arc strictly reduces total $\Delta v$.

## Expansion

Breaking this result into ready concept pages requires:

1. **Convex measure-valued formulation and Carathéodory bound.** Formulate minimum-fuel linear impulsive control as minimizing total variation $\|\mu\|_{\mathrm{TV}}$ of a vector Borel measure $\mu$ on $[0, T]$ subject to $\int_0^T \Phi(T - t) B\,d\mu(t) = \Delta X$, and apply Carathéodory's theorem on the compact curve $\{\Phi(T-t)Bu : t \in [0, T],\, \|u\|_2 = 1\} \subset \mathbb{R}^6$ to prove existence of an optimal schedule with at most 6 (or 4 in-plane) impulses.
2. **Convex duality and Lawden sufficiency for linear systems.** Derive the dual problem $\max_{\lambda_f} \{\lambda_f^\top \Delta X : \|B^\top \Phi(T-t)^\top \lambda_f\|_2 \le 1\ \forall t \in [0, T]\}$ and prove zero duality gap via strong duality, yielding both necessity and sufficiency of the three Lawden primer conditions.
3. **Primer-vector impulse-addition test (Lion–Handelsman).** For nonzero endpoint impulses, invertible $\Phi_{rv}(T)$ and the primer vector normalized at both endpoints, prove that if $\|p(t_m)\|_2 > 1$ at an interior time $t_m \in (0, T)$, inserting a small midcourse impulse aligned with $p(t_m)$ gives a first-order $\Delta v$ reduction proportional to $(1 - \|p(t_m)\|_2)\|\delta v\| < 0$.

## Depends on

- [Closed-form Clohessy–Wiltshire state-transition matrix](clohessy-wiltshire-state-transition-matrix.md)
- [Clohessy–Wiltshire two-impulse rendezvous targeting and singular transfer times](cw-two-impulse-rendezvous-targeting-and-singular-transfer-times.md)

## Proof depends on

- [Closed-form Clohessy–Wiltshire state-transition matrix](clohessy-wiltshire-state-transition-matrix.md)

## Background

- [Primer equation on thrust and coast arcs of a normal extremal](../../../../Analysis/control-theory/optimal-robust-and-adaptive-control/minimum-fuel-space-trajectories/normal-extremal-primer-equation.md): the primer equation and thrust rule for the nonlinear bounded-thrust transfer

## Sources

- J. E. Prussing, *Optimal two- and three-impulse fixed-time rendezvous in the vicinity of a circular orbit*, AIAA Journal 8(7) (1970), 1221–1228, [doi:10.2514/3.5876](https://doi.org/10.2514/3.5876), Sections 2–4.
- L. W. Neustadt, *Optimization, a moment problem, and nonlinear programming*, Journal of the Society for Industrial and Applied Mathematics Series A Control 2(1) (1964), 33–53, [doi:10.1137/0302004](https://doi.org/10.1137/0302004), Theorem 2 (Upper bound on number of impulses).
- P. M. Lion and M. Handelsman, *Primer vector on fixed-time impulsive trajectories*, AIAA Journal 6(1) (1968), 127–132, [doi:10.2514/3.4452](https://doi.org/10.2514/3.4452), Section II.
