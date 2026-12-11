# Hermann–Krener nonlinear observability rank condition

A smooth control-affine system $\dot x = f(x) + \sum_{j=1}^m g_j(x) u_j$ with smooth output $y = h(x)$ is locally weakly observable at $x_0$ whenever the differentials of the iterated Lie derivatives of $h$ along $f, g_1, \dots, g_m$ span the cotangent space at $x_0$ (the observability rank condition).

Let $M$ be a smooth $n$-dimensional manifold (for example, an open subset of $\mathbb{R}^n$), let $f, g_1, \dots, g_m$ be smooth vector fields on $M$, and let $h = (h_1, \dots, h_p) : M \to \mathbb{R}^p$ be a smooth output map defining the control-affine system $\dot x = f(x) + \sum_{j=1}^m g_j(x) u_j$, $y = h(x)$. Define the **observation space** $\mathcal{O}$ as the smallest real vector space of smooth functions on $M$ containing $h_1, \dots, h_p$ and closed under Lie differentiation $L_f, L_{g_1}, \dots, L_{g_m}$, and define the **observability codistribution** at $x \in M$ by

$$
d\mathcal{O}(x) = \operatorname{span}_{\mathbb{R}} \{ d\phi(x) : \phi \in \mathcal{O} \} \subseteq T_x^* M.
$$

Say that $x_0 \in M$ is **locally weakly observable** if there exists a neighborhood $U$ of $x_0$ such that for every open neighborhood $V \subseteq U$ of $x_0$ and every $x_1 \in V \setminus \{x_0\}$, there exists an admissible input $u$ whose trajectories from $x_0$ and $x_1$ stay in $V$ and produce distinct output histories $y(t)$.

**Theorem (Hermann–Krener, 1977).**

1. **Sufficiency (Observability Rank Condition, ORC).** If $\dim d\mathcal{O}(x_0) = n$, then the system is locally weakly observable at $x_0$.

2. **Generic necessity.** Conversely, if the system is locally weakly observable everywhere on $M$, then $\dim d\mathcal{O}(x) = n$ holds on an open dense subset of $M$.

**Proof.** If $\dim d\mathcal{O}(x_0) = n$, choose $n$ functions $\phi_1, \dots, \phi_n \in \mathcal{O}$ whose differentials $d\phi_1(x_0), \dots, d\phi_n(x_0)$ form a basis of $T_{x_0}^* M$. By the inverse function theorem, $\Phi = (\phi_1, \dots, \phi_n)$ is a diffeomorphism on a sufficiently small open neighborhood $U$ of $x_0$, so distinct points $x_0 \ne x_1$ in any $V \subseteq U$ satisfy $\phi_k(x_0) \ne \phi_k(x_1)$ for some $k$. Because each $\phi_k$ is built from $h$ by finitely many Lie derivatives along $f, g_1, \dots, g_m$, evaluating piecewise-constant input trajectories staying inside $V$ recovers the values $\phi_k(x)$ from the output $y(t)$ and its time derivatives at switching times, distinguishing $x_0$ from $x_1$. Generic necessity follows from the constant-rank theorem on the open dense set where $\dim d\mathcal{O}(x)$ is locally maximal: if that rank were $r < n$, integral submanifolds of $(d\mathcal{O})^\perp$ would consist of locally indistinguishable states.

## Depends on

- [Inverse function theorem](../../../Analysis/calculus-in-normed-spaces/inverse-function-theorem.md)

## Proof depends on

- [Inverse function theorem](../../../Analysis/calculus-in-normed-spaces/inverse-function-theorem.md)

## Background

- [Observability of discrete-time linear systems over a finite horizon](../../../Analysis/control-theory/observability-of-linear-systems/observability-rank-condition-discrete-time.md): linear special case of the observability rank condition.
- [Observability Gramian of a time-varying linear system](../../../Analysis/control-theory/observability-of-linear-systems/observability-gramian-time-varying.md): linear time-varying observability.

## Sources

- R. Hermann and A. J. Krener, *Nonlinear Controllability and Observability*, IEEE Transactions on Automatic Control 22(5) (1977), 728–740, [doi:10.1109/TAC.1977.1101601](https://doi.org/10.1109/TAC.1977.1101601), local weak observability and the observability rank condition.
