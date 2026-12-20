# Robust positively invariant sets and error tubes for linear systems

For a discrete-time linear error dynamics $e_{k+1} = A_K e_k + w_k$ with Schur-stable $A_K = A + B K$ and compact disturbance set $W$, the infinite Minkowski series $Z_\infty = \bigoplus_{i=0}^\infty A_K^i W$ is compact and minimal among all closed robust positively invariant (RPI) sets, and Pontryagin tightening guarantees hard constraint satisfaction inside the error tube.

Consider a disturbed discrete-time linear time-invariant system $x_{k+1} = A x_k + B u_k + w_k$ ($A \in \mathbb{R}^{n \times n}$, $B \in \mathbb{R}^{n \times m}$) with state and input constraint sets $\mathbb{X} \subseteq \mathbb{R}^n$, $\mathbb{U} \subseteq \mathbb{R}^m$ and compact disturbance set $W \subset \mathbb{R}^n$ containing the origin. Fix a feedback gain $K \in \mathbb{R}^{m \times n}$ such that $A_K = A + B K$ is Schur stable (spectral radius $\rho(A_K) < 1$). Call a nonempty set $Z \subseteq \mathbb{R}^n$ **robust positively invariant (RPI)** for $e_{k+1} = A_K e_k + w_k$, $w_k \in W$, if $A_K Z \oplus W \subseteq Z$ (with Minkowski sum $P \oplus Q = \{p + q : p \in P,\, q \in Q\}$), and define the Pontryagin set difference $P \ominus Q = \{p : p + Q \subseteq P\}$.

1. **Minimal RPI set.** The infinite Minkowski series

    $$
    Z_\infty = \bigoplus_{i=0}^\infty A_K^i W = \left\{ \sum_{i=0}^\infty A_K^i w_i : w_i \in W \right\}
    $$

    is well-defined, nonempty, compact, convex whenever $W$ is convex, satisfies $A_K Z_\infty \oplus W = Z_\infty$, and is contained in every closed RPI set $Z \subseteq \mathbb{R}^n$ (hence $Z_\infty$ is the unique minimal closed RPI set).

2. **Pontryagin-difference constraint tightening.** For any RPI set $Z \subseteq \mathbb{R}^n$, define the tightened sets $\bar{\mathbb{X}} = \mathbb{X} \ominus Z$ and $\bar{\mathbb{U}} = \mathbb{U} \ominus K Z$. Whenever $x \in \bar x \oplus Z$ with $\bar x \in \bar{\mathbb{X}}$ and $\bar u \in \bar{\mathbb{U}}$, the actual state and ancillary control $u = \bar u + K(x - \bar x)$ satisfy $x \in \mathbb{X}$ and $u \in \mathbb{U}$.

**Proof.** Since $\rho(A_K) < 1$, Gelfand's formula yields constants $C \ge 1$ and $\lambda \in (0, 1)$ with $\|A_K^i\|_2 \le C \lambda^i$ for all $i \ge 0$; since $W$ is compact (bounded by $M$), $\sum_{i=0}^\infty \|A_K^i w_i\|_2 \le C M / (1 - \lambda) < \infty$ converges uniformly on the compact product $W^{\mathbb{N}}$ (compact by Tychonoff's theorem). Hence the continuous summation map $\Sigma : W^{\mathbb{N}} \to \mathbb{R}^n$ has compact image $Z_\infty$ (convex if $W$ is convex), and shifting sequences by one index gives $A_K Z_\infty \oplus W = Z_\infty$. For any closed RPI set $Z$ and any $z_0 \in Z$, induction gives $A_K^k z_0 + \sum_{i=0}^{k-1} A_K^i w_i \in Z$ for every $k \ge 1$ and $w_i \in W$; letting $k \to \infty$ sends $A_K^k z_0 \to 0$ and closedness of $Z$ yields $\sum_{i=0}^\infty A_K^i w_i \in Z$, proving $Z_\infty \subseteq Z$ and part 1. For part 2, $x - \bar x \in Z$ implies $x \in \bar{\mathbb{X}} \oplus Z \subseteq \mathbb{X}$ and $u \in \bar{\mathbb{U}} \oplus K Z \subseteq \mathbb{U}$ directly from the definition of $\ominus$.

## Depends on

- [Discrete-time LTI control systems](../../../Analysis/control-theory/safety-hybrid-and-human-in-the-loop-control/discrete-time-systems-and-safety/reachability-and-stability-decision-problems/discrete-time-lti-control-systems.md)

## Proof depends on

- [Discrete-time LTI control systems](../../../Analysis/control-theory/safety-hybrid-and-human-in-the-loop-control/discrete-time-systems-and-safety/reachability-and-stability-decision-problems/discrete-time-lti-control-systems.md)

## Background

- [Value decrease, recursive feasibility and stability of nominal model predictive control](../../../Analysis/control-theory/optimal-robust-and-adaptive-control/model-predictive-control/value-decrease-recursive-feasibility-and-stability-of-nominal-mpc.md): nominal MPC framework paired with RPI tubes.

## Sources

- I. Kolmanovsky and E. G. Gilbert, *Theory and Computation of Disturbance Invariant Sets for Discrete-Time Linear Systems*, Mathematical Problems in Engineering 4(4) (1998), 317–367, [doi:10.1155/s1024123x98000866](https://doi.org/10.1155/s1024123x98000866), minimal robust positively invariant sets for discrete-time linear systems.
- D. Q. Mayne, M. M. Seron, and S. V. Raković, *Robust Model Predictive Control of Constrained Linear Systems with Bounded Disturbances*, Automatica 41(2) (2005), 219–224, [doi:10.1016/j.automatica.2004.08.019](https://doi.org/10.1016/j.automatica.2004.08.019), robust positively invariant sets and tightened nominal constraints.
