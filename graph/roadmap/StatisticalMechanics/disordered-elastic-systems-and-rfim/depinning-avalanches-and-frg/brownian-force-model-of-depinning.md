# Brownian Force Model of elastic interface depinning

The Brownian Force Model (BFM) drives an elastic interface with parabolic confinement $m^2(w - u_x)$ through site-independent Brownian pinning forces $F(x, u)$, yielding an exact, analytically solvable mean-field theory of depinning avalanches.

Let $d \ge 0$ (where $d = 0$ is the single-particle Alessandro–Beatrice–Bertotti–Montorsi (ABBM) model and $d \ge 1$ is the spatially extended interface on a finite lattice $\Lambda \subset \mathbb{Z}^d$ with periodic or free boundary conditions so that $\sum_{x \in \Lambda} (\Delta u)_x = 0$), and fix viscosity $\eta > 0$, confining mass $m > 0$, elastic stiffness $\kappa \ge 0$, and disorder strength $\sigma > 0$.

**Definition.** The *Brownian Force Model (BFM)* consists of the overdamped elastic interface equation in a parabolic confining well centered at a nondecreasing driving trajectory $w : [0, \infty) \to \mathbb{R}$,

$$
\eta\, \frac{\partial u}{\partial t}(x, t) = \kappa (\Delta u)(x, t) + m^2\bigl(w(t) - u(x, t)\bigr) + F\bigl(x, u(x, t)\bigr),
$$

where the quenched pinning forces $(F(x, \cdot))_{x \in \Lambda}$ are independent two-sided Brownian motions in the displacement coordinate $u \in \mathbb{R}$ with increment variance $\mathbb{E}[(F(x, u) - F(x, u'))^2] = 2 \sigma |u - u'|$ for all $u, u' \in \mathbb{R}$ at each site $x$.

Because Brownian paths $F(x, \cdot)$ are not Lipschitz, forward-moving solutions with $\dot{u}_x(t) \ge 0$ are formulated rigorously via the equivalent nonnegative velocity SDE: setting $v_x(t) := \dot{u}_x(t) \ge 0$ for any nondecreasing driving trajectory $w(t)$ (with $dw(t) \ge 0$),

$$
\eta\, dv_x(t) = \bigl(\kappa (\Delta v)_x(t) - m^2 v_x(t)\bigr)\, dt + m^2\, dw(t) + \sqrt{2 \sigma\, v_x(t)}\, dB_x(t),
$$

with independent standard Brownian motions $(B_x)_{x \in \Lambda}$; the $\sqrt{v_x(t)}$ diffusion coefficient vanishes at $v_x = 0$ while the drift is nonnegative there, keeping $v_x(t) \ge 0$ for all $t \ge 0$ without needing reflection (and summing over $\Lambda$ under periodic or free boundary conditions turns the integrated velocity $V_t = \sum_{x \in \Lambda} v_x(t)$ into a continuous-state branching Feller diffusion with immigration).

In the *quasi-static limit* ($\dot{w} \to 0^+$), increasing $w$ by an increment $\delta w > 0$ from a pinned equilibrium configuration $u(x; w)$ advances the interface monotonically to a new pinned configuration $u(x; w + \delta w) \ge u(x; w)$ with total *avalanche size*

$$
S := \sum_{x \in \Lambda} \bigl(u(x; w + \delta w) - u(x; w)\bigr) \ge 0,
\qquad
\text{with total driving increment } w_0 := |\Lambda|\, \delta w.
$$

## Depends on

- [Overdamped elastic interface depinning dynamics](overdamped-elastic-depinning-dynamics.md): overdamped elastic depinning equation in a parabolic well

## Proof depends on

None.

## Background

- [Middleton's no-passing theorem](middleton-no-passing-theorem.md): smooth Lipschitz no-passing theorem whose forward monotonicity is replaced in the BFM by the nonnegative velocity SDE

## Sources

- P. Le Doussal and K. J. Wiese, "Driven particle in a random landscape: Disorder correlator, avalanche distribution, and extreme value statistics of records", *Physical Review E* 79 (2009), 051105, §II–III, [doi:10.1103/PhysRevE.79.051105](https://doi.org/10.1103/PhysRevE.79.051105).
- P. Le Doussal and K. J. Wiese, "Avalanche dynamics of elastic interfaces", *Physical Review E* 88 (2013), 022106, §II–III, [doi:10.1103/PhysRevE.88.022106](https://doi.org/10.1103/PhysRevE.88.022106).
- K. J. Wiese, "Theory and experiments for disordered elastic manifolds, depinning, avalanches, and sandpiles", *Reports on Progress in Physics* 85 (2022), 086502, §4.1, [doi:10.1088/1361-6633/ac4648](https://doi.org/10.1088/1361-6633/ac4648).
