# Two-player zero-sum differential game for spacecraft proximity safety

Collision-free proximity operations under bounded thruster control $u \in \mathcal{U}$ and worst-case disturbance $d \in \mathcal{D}$ are formulated as a two-player zero-sum differential game whose Elliott–Kalton lower value function $V(x, t)$ is the infimum over disturbance strategies of the supremum over controls of the minimum signed margin to a keep-out set over $[t, 0]$.

Consider a continuous-time spacecraft proximity-operations system on $\mathbb{R}^n$ ($t \le 0$):

$$
\dot x(s) = f\bigl(x(s), u(s), d(s)\bigr), \qquad s \in [t, 0], \qquad x(t) = x,
$$

where the thruster control takes values in a compact set $\mathcal{U} \subset \mathbb{R}^m$, the adversarial disturbance (modeling thruster misfire, differential drag, unmodeled perturbations, or tumbling-target motion) takes values in a compact set $\mathcal{D} \subset \mathbb{R}^p$, and $f : \mathbb{R}^n \times \mathcal{U} \times \mathcal{D} \to \mathbb{R}^n$ is continuous, bounded, and uniformly Lipschitz continuous in $x$ uniformly over $(u, d) \in \mathcal{U} \times \mathcal{D}$. Let $\mathfrak{U}(t)$ and $\mathfrak{D}(t)$ denote the sets of measurable control and disturbance signals on $[t, 0]$.

Let $\mathcal{K} \subset \mathbb{R}^n$ be a closed failure/keep-out set represented as the zero sublevel set of a bounded, Lipschitz continuous **target function** $\ell : \mathbb{R}^n \to \mathbb{R}$:

$$
\mathcal{K} = \{x \in \mathbb{R}^n : \ell(x) \le 0\}.
$$

A **non-anticipative strategy** for the disturbance player is a map $\beta : \mathfrak{U}(t) \to \mathfrak{D}(t)$ such that whenever $u_1(s) = u_2(s)$ for a.e. $s \in [t, \tau]$, one has $(\beta[u_1])(s) = (\beta[u_2])(s)$ for a.e. $s \in [t, \tau]$ (for every $\tau \in [t, 0]$); denote the class of such strategies by $\mathcal{B}(t)$.

The **avoid-game lower value function** (giving the disturbance the informational advantage so safety guarantees are conservative) is defined for $(x, t) \in \mathbb{R}^n \times (-\infty, 0]$ by

$$
V(x, t) = \inf_{\beta \in \mathcal{B}(t)} \sup_{u \in \mathfrak{U}(t)} \min_{s \in [t, 0]} \ell\bigl(\xi_{x,t}^{u, \beta[u]}(s)\bigr),
$$

where $\xi_{x,t}^{u, d}$ is the unique Carathéodory trajectory starting at $x(t) = x$, so $V(x, t)$ is the infimal value, over the non-anticipative strategies of the disturbance, of the best minimum margin $\ell$ over $[t, 0]$ that the chaser's controls can approach. Neither the infimum nor the supremum has to be attained.

## Depends on

- [Viscosity solution of a first-order equation](../../../../Analysis/partial-differential-equations/viscosity-solutions-of-hamilton-jacobi-equations/is-viscosity-solution.md)

## Proof depends on

- [Viscosity solution of a first-order equation](../../../../Analysis/partial-differential-equations/viscosity-solutions-of-hamilton-jacobi-equations/is-viscosity-solution.md)

## Sources

- L. C. Evans and P. E. Souganidis, *Differential games and representation formulas for solutions of Hamilton–Jacobi–Isaacs equations*, Indiana University Mathematics Journal 33(5) (1984), 773–797, [doi:10.1512/iumj.1984.33.33040](https://doi.org/10.1512/iumj.1984.33.33040), Sections 1–2 (Elliott–Kalton non-anticipative strategies and lower value function).
- I. M. Mitchell, A. M. Bayen, and C. J. Tomlin, *A time-dependent Hamilton–Jacobi formulation of reachable sets for continuous dynamic games*, IEEE Transactions on Automatic Control 50(7) (2005), 947–957, [doi:10.1109/TAC.2005.851439](https://doi.org/10.1109/TAC.2005.851439), Sections II–III (Avoid differential game).
