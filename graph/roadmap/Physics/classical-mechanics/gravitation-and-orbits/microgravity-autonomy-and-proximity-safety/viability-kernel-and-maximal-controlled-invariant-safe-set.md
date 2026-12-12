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

Equivalently, $\operatorname{Viab}_F(\mathcal{S})$ is the unique **maximal closed viable (controlled forward-invariant) subset** of $\mathcal{S}$: it is closed, viable, and contains every viable subset $K \subseteq \mathcal{S}$.

2. **Robust discriminating kernel.** In the presence of an adversarial bounded disturbance $d \in \mathcal{D}$ ($\dot x = f(x, u, d)$), the **discriminating kernel** $\operatorname{Disc}_f(\mathcal{S})$ is the largest closed subset $K \subseteq \mathcal{S}$ from every point of which the controller has a non-anticipative strategy keeping $x(t) \in \mathcal{S}$ for all $t \ge 0$ against every measurable disturbance signal $d : [0, \infty) \to \mathcal{D}$.

## Depends on

- [Controlled invariant sets are traps for the environment](../../../../Analysis/control-theory/discrete-time-systems-and-safety/controlled-invariant-sets-are-traps-for-the-environment.md)
- [Two-player zero-sum differential game for spacecraft proximity safety](two-player-zero-sum-differential-game-for-proximity-safety.md)

## Proof depends on

- [Controlled invariant sets are traps for the environment](../../../../Analysis/control-theory/discrete-time-systems-and-safety/controlled-invariant-sets-are-traps-for-the-environment.md)

## Sources

- J.-P. Aubin, *Viability Theory*, Birkhäuser (1991; Modern Birkhäuser Classics reprint, 2009), [doi:10.1007/978-0-8176-4910-4](https://doi.org/10.1007/978-0-8176-4910-4), Chapter 4, Section 4.1 (Viability kernel theorem).
- J.-P. Aubin, A. M. Bayen, and P. Saint-Pierre, *Viability Theory: New Directions*, 2nd edition, Springer, 2011, [doi:10.1007/978-3-642-16684-6](https://doi.org/10.1007/978-3-642-16684-6), Chapter 2 and Chapter 11 (Viability and discriminating kernels).
