# Boltzmann's H-theorem for the spatially homogeneous equation

For the elastic Boltzmann collision operator, the entropy dissipation $D(f) = -\int Q(f, f)\log f\,dv$ is nonnegative and vanishes exactly when gains and losses balance collision by collision; along classical solutions $H(f) = \int f\log f$ is nonincreasing.

Let $Q$ be the [elastic Boltzmann collision operator](elastic-boltzmann-collision-operator.md) with a kernel $B \ge 0$ satisfying its standing cutoff assumption with exponent $\gamma \in [0, 1]$: $\int_{S^2} B(r, \cos\theta)\,d\sigma \le C(1 + r)^\gamma$ for every $r > 0$. Write $f = f(v)$, $f_* = f(v_*)$, $f' = f(v')$, $f'_* = f(v'_*)$.

**Statement.**

1. (Weak form.) For measurable $f \ge 0$ with $(1 + |v|)^{2 + \gamma} f \in L^1$ and measurable $\varphi$ with $|\varphi(v)| \le C(1 + |v|^2)$,

    $$
    \int Q(f, f)\varphi\,dv = \frac14\iiint B\,(f'f'_* - ff_*)(\varphi + \varphi_* - \varphi' - \varphi'_*)\,d\sigma\,dv_*\,dv.
    $$

2. (Conservation.) For $\varphi \in \{1, v_1, v_2, v_3, |v|^2\}$, $\int Q(f, f)\varphi\,dv = 0$.
3. (Entropy dissipation.) If moreover $f > 0$ and $|\log f(v)| \le C(1 + |v|^2)$, then

    $$
    D(f) := -\int Q(f, f)\log f\,dv = \frac14\iiint B\,(f'f'_* - ff_*)\log\frac{f'f'_*}{ff_*}\,d\sigma\,dv_*\,dv \ge 0,
    $$

    with equality if and only if $f'f'_* = ff_*$ for $B\,d\sigma\,dv_*\,dv$-almost every $(v, v_*, \sigma)$.

4. (Monotonicity.) If $f : [0, T] \times \mathbb R^3 \to (0, \infty)$ is a classical solution of $\partial_tf = Q(f, f)$ for which parts 1–3 apply uniformly in $t$ and differentiation under $\int f\log f\,dv$ is justified, then $\frac{d}{dt}H(f(t)) = -D(f(t)) \le 0$.

**Scope.** This is a statement about the Boltzmann equation, a kinetic model whose derivation assumes molecular chaos (uncorrelated velocities before collisions); it does not claim that reversible microscopic dynamics are irreversible. That equality forces a Maxwellian is the separate page [equality in the H-theorem](maxwellians-and-equality-in-the-h-theorem.md).

## Depends on

- [Elastic Boltzmann collision operator](elastic-boltzmann-collision-operator.md)

## Proof depends on

- [Elastic Boltzmann collision operator](elastic-boltzmann-collision-operator.md)

## Expansion

Absolute convergence: by the involution, the gain term with weight $|\varphi|$ equals $\iiint B ff_*|\varphi'|$, and $|\varphi'| + |\varphi'_*| + |\varphi| + |\varphi_*| \le 4C(1 + |v|^2 + |v_*|^2)$ by energy conservation; with $\int_{S^2} B\,d\sigma \le C(1 + |v|)^\gamma(1 + |v_*|)^\gamma$ the integrand is bounded by a multiple of $\big((1 + |v|)^{2+\gamma}(1 + |v_*|)^\gamma + (1 + |v|)^\gamma(1 + |v_*|)^{2+\gamma}\big) ff_*$, which is integrable. The same bound applies to $\varphi = \log f$ in part 3. Without the extra moment the step fails for $\gamma > 0$: for hard spheres and $f = (1 + |v|^2)^{-11/4}$, which has $(1 + |v|^2) f \in L^1 \cap L^\infty$, the loss term with $\varphi = |v|^2$ diverges. Average the four forms of $\int Q\varphi$ obtained from the two measure-preserving involutions of the collision map (exchange $v \leftrightarrow v_*$ with $\sigma \mapsto -\sigma$, and pre $\leftrightarrow$ post collision); Fubini applies. Part 2 uses $\varphi + \varphi_* = \varphi' + \varphi'_*$ for these $\varphi$. Part 3 takes $\varphi = \log f$ and uses $(x - y)\log(x/y) \ge 0$ for $x, y > 0$, with equality iff $x = y$. Part 4 differentiates $\int f\log f$ and uses $\int Q = 0$.

## Sources

- M. Kardar, *Statistical Mechanics I*, MIT OpenCourseWare 8.333, Fall 2013, [Lecture 9, Lecture Note 9 (PDF)](https://ocw.mit.edu/courses/8-333-statistical-mechanics-i-statistical-mechanics-of-particles-fall-2013/resources/lecture-9/), Section III.E, Eqs. (III.42)–(III.50), and the discussion of irreversibility and molecular chaos.
- C. Villani, *A review of mathematical topics in collisional kinetic theory*, in *Handbook of Mathematical Fluid Dynamics*, Vol. I, North-Holland (2002), [doi:10.1016/S1874-5792(02)80004-0](https://doi.org/10.1016/S1874-5792(02)80004-0) (weak form of the collision operator and the H-theorem).
- L. Boltzmann, *Weitere Studien über das Wärmegleichgewicht unter Gasmolekülen*, Sitzungsberichte der Kaiserlichen Akademie der Wissenschaften in Wien, Mathematisch-Naturwissenschaftliche Classe 66, 275–370 (1872).
