# Clohessy–Wiltshire secular drift invariant and bounded 2:1 periodic relative orbit

Along every unforced Clohessy–Wiltshire trajectory with $n > 0$, the quantity $c = 2n x(t) + \dot y(t)$ is invariant, and $c = 0$ is necessary and sufficient for boundedness (equivalently $2\pi/n$-periodicity), in which case the in-plane motion traverses a 2:1 retrograde relative ellipse if its radial amplitude is positive, and rests at a point otherwise, with a decoupled harmonic cross-track oscillation.

Consider the unforced Clohessy–Wiltshire relative orbital equations with mean motion $n > 0$:

$$
\ddot x - 2n\dot y - 3n^2 x = 0, \qquad \ddot y + 2n\dot x = 0, \qquad \ddot z + n^2 z = 0,
$$

with initial conditions $(x(0), y(0), z(0), \dot x(0), \dot y(0), \dot z(0)) = (x_0, y_0, z_0, \dot x_0, \dot y_0, \dot z_0) \in \mathbb{R}^6$. Define the **secular drift invariant**

$$
c = 2n x_0 + \dot y_0.
$$

**Theorem (Clohessy–Wiltshire boundedness and 2:1 periodic relative ellipse).**

1. **First integral.** For all $t \in \mathbb{R}$, $2n x(t) + \dot y(t) = c$.
2. **Necessary and sufficient boundedness / periodicity criterion.** The trajectory $(x(t), y(t), z(t))$ is bounded on $\mathbb{R}$ (equivalently, bounded on $[0, \infty)$, or periodic with orbital period $T = 2\pi / n$) if and only if $c = 0$, i.e., $\dot y_0 = -2n x_0$.
3. **2:1 retrograde relative ellipse and decoupled out-of-plane motion.** Whenever $c = 0$, setting $y_c = y_0 - \frac{2\dot x_0}{n}$, the exact solution for all $t \in \mathbb{R}$ is

    $$
    x(t) = x_0 \cos(nt) + \frac{\dot x_0}{n}\sin(nt), \qquad y(t) = y_c - 2 x_0 \sin(nt) + \frac{2\dot x_0}{n}\cos(nt),
    $$

    $$
    z(t) = z_0 \cos(nt) + \frac{\dot z_0}{n}\sin(nt).
    $$

    Let $A = \sqrt{x_0^2 + (\dot x_0/n)^2}$. If $A > 0$, then in the $(x, y)$ orbital plane $(x(t), y(t))$ traverses a centered 2:1 retrograde ellipse about $(0, y_c)$ with radial semi-axis $A$ and along-track semi-axis $2A$; if $A = 0$, it stays at the point $(0, y_c)$. For $A > 0$ the ellipse is

    $$
    \frac{x(t)^2}{A^2} + \frac{(y(t) - y_c)^2}{(2A)^2} = 1,
    $$

    traversed clockwise in the $(x, y)$ plane (opposite to the target's orbital angular momentum).

## Depends on

- [Clohessy–Wiltshire (Hill) linearized relative orbital equations](clohessy-wiltshire-linearized-relative-equations.md)
- [Closed-form Clohessy–Wiltshire state-transition matrix](clohessy-wiltshire-state-transition-matrix.md)

## Proof depends on

- [Closed-form Clohessy–Wiltshire state-transition matrix](clohessy-wiltshire-state-transition-matrix.md)

## Sources

- W. H. Clohessy and R. S. Wiltshire, *Terminal guidance system for satellite rendezvous*, Journal of the Aerospace Sciences 27(9) (1960), 653–658, [doi:10.2514/8.8704](https://doi.org/10.2514/8.8704), Section 'Relative Motion Equations'.
- W. Fehse, *Automated Rendezvous and Docking of Spacecraft*, Cambridge University Press, 2003, [doi:10.1017/CBO9780511543388](https://doi.org/10.1017/CBO9780511543388), Section 3.3.3 (Natural periodic relative orbits and the no-drift condition).
- K. T. Alfriend, S. R. Vadali, P. Gurfil, J. P. How, and L. S. Breger, *Spacecraft Formation Flying: Dynamics, Control and Navigation*, Butterworth-Heinemann / Elsevier, 2010, [doi:10.1016/C2009-0-17485-8](https://doi.org/10.1016/C2009-0-17485-8), Section 5.2 (Bounded relative motion condition).
