# Two-impulse Lambert orbital rendezvous velocity budget and multi-revolution branches

Given departure and arrival epochs $t_1 < t_2$ with non-collinear Keplerian positions $r_1(t_1)$ and $r_2(t_2)$, the zero-revolution Lambert arc determines the two-impulse rendezvous cost $\Delta v(t_1, t_2) = \|v_{T,1} - v_1(t_1)\|_2 + \|v_2(t_2) - v_{T,2}\|_2$, while sufficiently long flight times admit pairs of multi-revolution branches.

Let a chaser and target move on two Keplerian orbits $(r_1(t), v_1(t))$ and $(r_2(t), v_2(t))$ about a primary of gravitational parameter $\mu > 0$. Fix departure time $t_1$ and arrival time $t_2 = t_1 + \Delta t$ ($\Delta t > 0$) such that $r_1 = r_1(t_1) \neq 0$ and $r_2 = r_2(t_2) \neq 0$ are non-collinear, and fix a transfer sense (prograde or retrograde) fixing the transfer angle $\Delta\nu \in (0, 2\pi) \setminus \{\pi\}$. Set $c_{\mathrm{ch}} = \|r_2 - r_1\| > 0$ and semiperimeter $s = \frac{1}{2}(\|r_1\| + \|r_2\| + c_{\mathrm{ch}})$.

**Theorem (Two-impulse Lambert rendezvous budget and branch structure).**

1. **Velocity budget.** For the unique zero-revolution transfer of [Uniqueness of the zero-revolution solution of Lambert's problem](../../../../Analysis/ordinary-differential-equations/mechanical-and-engineering-models/lambert-s-problem/uniqueness-of-the-zero-revolution-solution-of-lambert-s-problem.md) from $r_1$ at $t_1$ to $r_2$ at $t_2$ in the chosen sense, with departure and arrival velocities $v_{T,1}, v_{T,2} \in \mathbb{R}^3$, the two-impulse rendezvous cost is

    $$
    \Delta v_0(t_1, t_2) = \|v_{T,1} - v_1(t_1)\|_2 + \|v_2(t_2) - v_{T,2}\|_2.
    $$

2. **Multi-revolution branches ($N \ge 1$).** Parameterizing the $N$-revolution elliptic transfer family by the Lancaster–Blanchard variable $x \in (-1, 1)$ with semi-major axis $a(x) = s / (2(1 - x^2)) \ge s/2$ (Izzo 2015, Sections 2–3), the single-valued time-of-flight curve $t_N : (-1, 1) \to (0, \infty)$ diverges as $x \to \pm 1$, decreases strictly to a unique strictly positive global minimum $t_{\min}(N) > 0$ at $x_{\min}(N) \in (-1, 1)$, and increases strictly on $[x_{\min}(N), 1)$ (Battin 1999, Sections 7.1–7.3; Prussing & Conway 2013, Chapter 5); hence there exist **no** $N$-revolution transfers for $\Delta t < t_{\min}(N)$, a **unique** $N$-revolution transfer for $\Delta t = t_{\min}(N)$, and **exactly two** distinct $N$-revolution elliptic transfers for every $\Delta t > t_{\min}(N)$.

## Depends on

- [Vis-viva equation for a state of negative energy](../two-body-orbits-vis-viva-impulses-and-the-eccent/vis-viva.md)
- [Uniqueness of the zero-revolution solution of Lambert's problem](../../../../Analysis/ordinary-differential-equations/mechanical-and-engineering-models/lambert-s-problem/uniqueness-of-the-zero-revolution-solution-of-lambert-s-problem.md)

## Proof depends on

- [Vis-viva equation for a state of negative energy](../two-body-orbits-vis-viva-impulses-and-the-eccent/vis-viva.md)
- [Uniqueness of the zero-revolution solution of Lambert's problem](../../../../Analysis/ordinary-differential-equations/mechanical-and-engineering-models/lambert-s-problem/uniqueness-of-the-zero-revolution-solution-of-lambert-s-problem.md)

## Background

- [Hohmann minimum between coplanar circular orbits](../two-body-orbits-vis-viva-impulses-and-the-eccent/two-impulse-transfers/minimum-cost-of-a-coplanar-two-impulse-transfer.md): global two-impulse minimum between coplanar circular orbits when transfer time is free
- [Kepler's equation has a unique solution and gives the time on an elliptic orbit](../../../../Analysis/ordinary-differential-equations/mechanical-and-engineering-models/kepler-s-equation/kepler-s-equation-has-a-unique-solution.md): Kepler's equation linking anomaly and time of flight

## Sources

- R. H. Battin, *An Introduction to the Mathematics and Methods of Astrodynamics*, Revised Edition, AIAA, 1999, [doi:10.2514/4.861543](https://doi.org/10.2514/4.861543), Chapter 7, Sections 7.1–7.3 (Lagrange's time-of-flight equation and multi-revolution Lambert branches).
- D. Izzo, *Revisiting Lambert's problem*, Celestial Mechanics and Dynamical Astronomy 121(1) (2015), 1–15, [doi:10.1007/s10569-014-9587-y](https://doi.org/10.1007/s10569-014-9587-y), Sections 2–3 (Lancaster–Blanchard variable $x$ and the time-of-flight equation).
- J. E. Prussing and B. A. Conway, *Orbital Mechanics*, 2nd edition, Oxford University Press, 2013, Chapter 5 (Lambert's problem and orbital rendezvous).
