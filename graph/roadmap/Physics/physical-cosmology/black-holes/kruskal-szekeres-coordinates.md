# Kruskal–Szekeres coordinates

Kruskal–Szekeres null coordinates $U, V$ put the Schwarzschild metric in the form $-(32M^3/r)e^{-r/2M}\,dU\,dV + r^2 d\Omega^2$ with $r$ a function of $UV$. The horizon becomes the regular null surfaces $U = 0$ and $V = 0$, and the metric extends analytically to the whole region $UV < 1$.

Use [the Schwarzschild metric](schwarzschild-metric.md) of mass $M > 0$ in geometric units. On the exterior $r > 2M$ let $r^* = r + 2M \ln(r/2M - 1)$ be the tortoise coordinate, $u = t - r^*$, $v = t + r^*$, and

$$
U = -e^{-u/4M}, \qquad V = e^{v/4M} ,
$$

so the exterior maps to the quadrant $U < 0 < V$.

1. On the exterior, $UV = -(r/2M - 1)\, e^{r/2M}$ and $-V/U = e^{t/2M}$, and the map $(t, r) \mapsto (U, V)$ is a diffeomorphism onto the quadrant.
2. In these coordinates

    $$
    g = -\frac{32 M^3}{r}\, e^{-r/2M}\, dU\, dV + r^2\, d\Omega^2 ,
    $$

    where $r = r(UV) = 2M\big(1 + W_0(-UV/e)\big)$ and $W_0$ is the principal branch of the Lambert $W$ function.

3. The function $r(UV)$ is real-analytic and positive exactly on $\{UV < 1\}$, so the formula of part 2 defines a real-analytic Lorentzian metric on $K = \{(U, V) \in \mathbb{R}^2 : UV < 1\} \times S^2$. This metric is Ricci-flat, it is isometric to the exterior on $U < 0 < V$ and to the interior on $U, V > 0$, and the surfaces $U = 0$ and $V = 0$, where $r = 2M$, are regular null hypersurfaces.
4. On $K$ the Kretschmann scalar is $48 M^2 / r(UV)^6$, so $UV \to 1$, where $r \to 0$, is a curvature singularity, and $K$ has two exterior and two interior regions related by $(U, V) \mapsto (-U, -V)$.

## Depends on

- [Schwarzschild metric](schwarzschild-metric.md): the metric being extended, with its Ricci-flatness and curvature scalar

## Proof depends on

- [Schwarzschild metric](schwarzschild-metric.md): the exterior and interior forms of the metric

## Expansion

Part 1: $UV = -e^{(v-u)/4M} = -e^{r^*/2M}$ and $-V/U = e^{(u+v)/4M}$. Part 2: $g_{tr}$-block is $-(1 - 2M/r)\, du\, dv$, and $dU\, dV = -UV\, du\, dv / (16M^2)$, so $-(1-2M/r)\,du\,dv = (1 - 2M/r)\, 16M^2\, dU\,dV / (UV)$, which simplifies with part 1. The Lambert form follows from $(x - 1)e^{x-1} = -UV/e$ with $x = r/2M$. Part 3: $W_0$ is analytic on $(-1/e, \infty)$ with $W_0 > -1$ there, and $-UV/e > -1/e$ iff $UV < 1$; Ricci-flatness transfers from the two regions by analyticity across the horizons. Subgoals for an expansion: the tortoise coordinate, the Lambert $W$ function and its analyticity, and the computation of the curvature of a metric of the form $-F(UV)\,dU\,dV + r(UV)^2 d\Omega^2$.

## Sources

- D. Tong, [*General Relativity*](https://www.damtp.cam.ac.uk/user/tong/gr/gr.pdf), Cambridge Part III lecture notes (2019), §6.1.4, Eqs. (6.11)–(6.15), pp. 247–248: the null coordinates $u, v$, the definition of $U, V$, the relations for $UV$ and $U/V$, the metric $-(32(GM)^3/r)e^{-r/2GM}dU\,dV + r^2d\Omega^2$, the horizons $U = 0$ and $V = 0$, and the singularity $UV = 1$. The explicit inverse through the principal branch $W_0$ of the Lambert function is a consequence of (6.13).
- M. D. Kruskal, "Maximal Extension of Schwarzschild Metric", *Physical Review* 119 (1960), 1743–1745. [doi:10.1103/PhysRev.119.1743](https://doi.org/10.1103/PhysRev.119.1743)
- G. Szekeres, "On the singularities of a Riemannian manifold", *Publicationes Mathematicae Debrecen* 7 (1960), 285–301.
- L. Susskind and A. Cabannes, *General Relativity: The Theoretical Minimum*, Basic Books, New York, 2023, ISBN 978-1-5416-0177-2, Lecture 8 (formation of a black hole; Kruskal coordinates). [publisher series page](https://www.hachettebookgroup.com/series/the-theoretical-minimum/)
- L. Susskind, The Theoretical Minimum, General Relativity (Fall 2012), lecture 8, "Formation of a black hole". [lecture page](https://theoreticalminimum.com/courses/general-relativity/2012/fall/lecture-8)
