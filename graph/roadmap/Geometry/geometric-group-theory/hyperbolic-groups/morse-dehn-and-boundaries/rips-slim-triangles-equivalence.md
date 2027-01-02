# Equivalence of Rips slim triangles and Gromov four-point hyperbolicity

In a geodesic metric space $(X, d)$, Rips $\delta$-slimness of geodesic triangles, Gromov $\delta'$-thinness via comparison tripods, and Gromov's $\delta''$-hyperbolic four-point condition are pairwise equivalent up to universal linear rescaling of the constants.

A geodesic triangle $\Delta(x, y, z)$ with sides $[x, y]$, $[y, z]$, $[z, x]$ in a geodesic metric space $(X, d)$ is **$\delta$-slim** (Rips condition, $\delta \ge 0$) if every point on each side lies at distance at most $\delta$ from the union of the other two sides:

$$
[x, y] \subseteq N_\delta\bigl([y, z] \cup [z, x]\bigr),
$$

and symmetrically for $[y, z]$ and $[z, x]$. It is **$\delta$-thin** if the canonical comparison map $f_\Delta : \Delta \to T_\Delta$ onto the metric tripod $T_\Delta$ with leg lengths $(y \cdot z)_x$, $(x \cdot z)_y$, $(x \cdot y)_z$ satisfies $d(u, v) \le \delta$ whenever $f_\Delta(u) = f_\Delta(v)$.

**Theorem (Gromov; Rips).** Let $(X, d)$ be a geodesic metric space. The following conditions are equivalent:

1. There exists $\delta_1 \ge 0$ such that every geodesic triangle in $X$ is $\delta_1$-slim (Rips condition).

2. There exists $\delta_2 \ge 0$ such that every geodesic triangle in $X$ is $\delta_2$-thin (tripod comparison condition).

3. There exists $\delta_3 \ge 0$ such that $X$ satisfies Gromov's $\delta_3$-hyperbolic four-point inequality: for all $w, x, y, z \in X$,

    $$
    (x \cdot z)_w \ge \min\bigl((x \cdot y)_w, (y \cdot z)_w\bigr) - \delta_3.
    $$

Specifically, $\delta_2$-thin immediately implies $\delta_2$-slim; $\delta_1$-slim implies $4\delta_1$-thin via the insize bound at internal points (Bridson–Haefliger, Proposition III.H.1.17); and $\delta_3$-hyperbolicity implies $4\delta_3$-thinness while $\delta_2$-thinness implies $\delta_2$-hyperbolicity.

## Depends on

- [Geodesic metric space](../../../../Geometry/metric-geometry/geodesics-in-metric-spaces/is-geodesic-space.md)
- [Gromov $\delta$-hyperbolic space](../../../metric-geometry/coarse-geometry/gromov-hyperbolic-spaces/is-delta-hyperbolic.md)
- [Thin geodesic triangles](../../../metric-geometry/coarse-geometry/gromov-hyperbolic-spaces/triangles-thin.md)

## Proof depends on

- [Geodesic triangles in a hyperbolic space are thin](../../../metric-geometry/coarse-geometry/gromov-hyperbolic-spaces/triangles-thin-2.md)
- [Thin triangles imply hyperbolicity](../../../metric-geometry/coarse-geometry/gromov-hyperbolic-spaces/is-delta-hyperbolic-of-triangles-thin.md)
- [Geodesic metric space](../../../../Geometry/metric-geometry/geodesics-in-metric-spaces/is-geodesic-space.md)

## Sources

- Martin R. Bridson and André Haefliger, *Metric Spaces of Non-Positive Curvature*, Grundlehren der mathematischen Wissenschaften 319, Springer, 1999, [DOI 10.1007/978-3-662-12494-9](https://doi.org/10.1007/978-3-662-12494-9), Chapter III.H, Proposition III.H.1.17 and Proposition III.H.1.22.
- M. Gromov, *Hyperbolic groups*, in *Essays in Group Theory* (S. M. Gersten, ed.), MSRI Publications 8, Springer, 1987, 75–263, [DOI 10.1007/978-1-4613-9586-7_3](https://doi.org/10.1007/978-1-4613-9586-7_3), Section 6.3.
