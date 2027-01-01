# Viability kernel and robust discriminating kernel for continuous-time safety

For a closed safe set $\mathcal{S} \subseteq \mathbb{R}^n$ and controlled dynamics $\dot x = f(x, u, d)$, the Aubin viability kernel $\operatorname{Viab}(\mathcal{S})$ (and its robust discriminating kernel under bounded disturbance $d \in \mathcal{D}$) is the largest subset of $\mathcal{S}$ from which safety can be maintained for all future time.

Let $\mathcal{S} \subseteq \mathbb{R}^n$ be a closed state constraint set (for example, the exterior of all keep-out zones intersected with a docking corridor and velocity envelope), and consider the controlled differential inclusion

$$
\dot x(t) \in F(x(t)) = \{f(x(t), u) : u \in \mathcal{U}\},
$$

where $\mathcal{U} \subset \mathbb{R}^m$ is compact and $F$ is Marchaud (upper semicontinuous with nonempty compact convex values and linear growth).

1. **Aubin viability kernel.** The **viability kernel** of $\mathcal{S}$ under $F$ is the set of all initial states from which at least one admissible trajectory remains in $\mathcal{S}$ for all $t \ge 0$:

    $$
    \operatorname{Viab}_F(\mathcal{S}) = \bigl\{x_0 \in \mathcal{S} : \exists\, x : [0, \infty) \to \mathbb{R}^n \text{ solving } \dot x \in F(x),\; x(0) = x_0,\; x(t) \in \mathcal{S}\ \forall t \ge 0\bigr\}.
    $$

    Equivalently, $\operatorname{Viab}_F(\mathcal{S})$ is the unique **maximal closed viable (controlled forward-invariant) subset** of $\mathcal{S}$: it is closed, viable, and contains every viable subset $K \subseteq \mathcal{S}$ (Aubin 1991, Chapter 4, Section 4.1).

2. **Robust discriminating kernel (Cardaliaguet 1996, Definition 2.3 and Theorem 3.2; Aubin–Bayen–Saint-Pierre 2011, Chapter 11).** For two-player disturbed dynamics $\dot x = f(x, u, d)$ with compact control set $\mathcal{U} \subset \mathbb{R}^m$, compact disturbance set $\mathcal{D} \subset \mathbb{R}^p$, continuous $f : \mathbb{R}^n \times \mathcal{U} \times \mathcal{D} \to \mathbb{R}^n$ bounded and uniformly Lipschitz in $x$ uniformly over $(u, d) \in \mathcal{U} \times \mathcal{D}$, and convex velocity sets $\{f(x, u, d) : u \in \mathcal{U}\}$ for every $(x, d) \in \mathbb{R}^n \times \mathcal{D}$, let $\mathfrak{U}_\infty$ and $\mathfrak{D}_\infty$ denote the measurable signals on $[0, \infty)$ into $\mathcal{U}$ and $\mathcal{D}$, and let $\mathcal{A}_\infty$ denote the **non-anticipative strategies of the controller**: maps $\alpha : \mathfrak{D}_\infty \to \mathfrak{U}_\infty$ such that whenever $d_1(s) = d_2(s)$ for a.e. $s \in [0, \tau]$, one has $(\alpha[d_1])(s) = (\alpha[d_2])(s)$ for a.e. $s \in [0, \tau]$ (for every $\tau \ge 0$). The **discriminating kernel** of $\mathcal{S}$ is

    $$
    \operatorname{Disc}_f(\mathcal{S}) = \bigl\{x_0 \in \mathcal{S} : \exists\,\alpha \in \mathcal{A}_\infty,\;\forall d \in \mathfrak{D}_\infty,\;\xi_{x_0}^{\alpha[d], d}(t) \in \mathcal{S}\ \forall t \ge 0\bigr\},
    $$

    where $\xi_{x_0}^{u, d}$ is the unique Carathéodory solution starting at $x_0$. Under these hypotheses $\operatorname{Disc}_f(\mathcal{S})$ is closed and equals the largest closed discriminating domain contained in $\mathcal{S}$ (here the controller holds the non-anticipative information advantage, dual to the disturbance-strategy convention used for the avoid-game lower value function and CBVF).

## Depends on

- [Controlled invariant sets are traps for the environment](../../../../Analysis/control-theory/safety-hybrid-and-human-in-the-loop-control/discrete-time-systems-and-safety/controlled-invariant-sets-are-traps-for-the-environment.md)
- [Two-player zero-sum differential game for spacecraft proximity safety](two-player-zero-sum-differential-game-for-proximity-safety.md)

## Proof depends on

- [Controlled invariant sets are traps for the environment](../../../../Analysis/control-theory/safety-hybrid-and-human-in-the-loop-control/discrete-time-systems-and-safety/controlled-invariant-sets-are-traps-for-the-environment.md)

## Sources

- J.-P. Aubin, *Viability Theory*, Birkhäuser (1991; Modern Birkhäuser Classics reprint, 2009), [doi:10.1007/978-0-8176-4910-4](https://doi.org/10.1007/978-0-8176-4910-4), Chapter 4, Section 4.1 (Viability kernel theorem).
- P. Cardaliaguet, *A differential game with two players and one target*, SIAM Journal on Control and Optimization 34(4) (1996), 1441–1460, [doi:10.1137/S036301299427223X](https://doi.org/10.1137/S036301299427223X), Section 2, Definition 2.3 and Theorem 3.2 (Discriminating kernel).
- J.-P. Aubin, A. M. Bayen, and P. Saint-Pierre, *Viability Theory: New Directions*, 2nd edition, Springer, 2011, [doi:10.1007/978-3-642-16684-6](https://doi.org/10.1007/978-3-642-16684-6), Chapter 2 and Chapter 11 (Viability and discriminating kernels).
