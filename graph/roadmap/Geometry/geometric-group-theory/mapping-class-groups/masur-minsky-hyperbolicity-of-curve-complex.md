# Masur–Minsky theorem: hyperbolicity of the curve complex

For every finite-type orientable surface $S = S_{g, n}$ with complexity $\xi(S) = 3g - 3 + n \ge 1$, the $1$-skeleton of Harvey's curve complex $\mathcal{C}(S)$ is Gromov $\delta$-hyperbolic (and, when $\xi(S) \ge 2$, uniformly $17$-hyperbolic in Hensel–Przytycki–Webb's sense, independent of $S$), and a mapping class $f \in \mathrm{Mod}(S)$ acts loxodromically on $\mathcal{C}(S)$ if and only if $f$ is pseudo-Anosov.

**Theorem (Masur–Minsky, 1999; Hensel–Przytycki–Webb, 2015).** Let $S = S_{g, n}$ be a connected orientable surface of finite type with complexity $\xi(S) = 3g - 3 + n \ge 1$, equipped with the unit-edge-length graph metric $d_{\mathcal{C}}$ on the $1$-skeleton $\mathcal{C}^{(1)}(S)$ of its curve complex.

1. (**Hyperbolicity — Masur–Minsky, Theorem 1.1.**) There exists $\delta = \delta(S) \ge 0$ such that $(\mathcal{C}^{(1)}(S), d_{\mathcal{C}})$ is Gromov $\delta$-hyperbolic.
2. (**Uniform hyperbolicity — Hensel–Przytycki–Webb, Theorem 1.1.**) For $\xi(S) \ge 2$, the hyperbolicity constant can be chosen **uniformly** across all surfaces $S_{g, n}$: every triangle in $\mathcal{C}^{(1)}(S)$ formed by geodesic edge-paths is $17$-centred, that is, some vertex is within distance $17$ of all three sides (Hensel–Przytycki–Webb's $17$-hyperbolicity, independent of $g$ and $n$).
3. (**Loxodromic characterization of pseudo-Anosov elements — Masur–Minsky, Proposition 4.6.**) A mapping class $f \in \mathrm{Mod}(S)$ is **pseudo-Anosov** if and only if $f$ acts loxodromically on $\mathcal{C}(S)$, meaning that for some (equivalently every) vertex $\alpha \in \mathcal{C}^{(1)}(S)$, the orbit map $k \mapsto f^k(\alpha)$ is a quasi-geodesic in $\mathcal{C}^{(1)}(S)$. Equivalently, the asymptotic translation length

    $$
    \tau_{\mathcal{C}}(f) = \lim_{k \to \infty} \frac{d_{\mathcal{C}}(\alpha, f^k(\alpha))}{k}
    $$

    is strictly positive, whereas periodic and reducible elements have bounded orbits and $\tau_{\mathcal{C}}(f) = 0$.

Together with Bowditch's acylindricity theorem (2008), the action $\mathrm{Mod}(S) \curvearrowright \mathcal{C}(S)$ exhibits every mapping class group with $\xi(S) \ge 1$ as an acylindrically hyperbolic group.

## Expansion

Decompose the modern unicorn-arc proof (Hensel–Przytycki–Webb, 2015) and the Masur–Minsky dynamical characterization into:

1. **Guessing-geodesics criterion for Gromov hyperbolicity (Bowditch / Masur–Minsky)**: a connected graph admitting a connected family of paths $\eta(x, y)$ with uniform slim-triangle and bounded-diameter properties for adjacent vertices is uniformly $\delta$-hyperbolic.
2. **Arc graphs and unicorn paths**: defining the arc graph $\mathcal{A}(S)$ and constructing **unicorn paths** between two arcs $a, b$ in minimal position by splicing prefixes of $a$ with suffixes of $b$ at intersection points.
3. **Uniform $7$-hyperbolicity of $\mathcal{A}(S)$ and passage to $\mathcal{C}(S)$**: proving unicorn triangles in $\mathcal{A}(S)$ are $1$-slim (yielding uniform hyperbolicity of $\mathcal{A}(S)$) and transferring via the coarse-Lipschitz arc-to-curve projection to $17$-centred triangles in $\mathcal{C}^{(1)}(S)$.
4. **Positive curve-complex translation length of pseudo-Anosov elements (Masur–Minsky, Proposition 4.6)**: using nested train-track splitting sequences carrying the unstable foliation of a pseudo-Anosov map to establish a uniform lower bound $d_{\mathcal{C}}(\alpha, f^k(\alpha)) \ge c(S) |k|$ for all $k \in \mathbb{Z}$.

## Depends on

- [Harvey's curve complex of a surface](curve-complex-of-a-surface.md)
- [Nielsen–Thurston classification of surface homeomorphisms](classification-of-mapping-classes.md)
- [Gromov $\delta$-hyperbolic space](../../../Geometry/metric-geometry/coarse-geometry/gromov-hyperbolic-spaces/is-delta-hyperbolic.md)

## Proof depends on

- [Harvey's curve complex of a surface](curve-complex-of-a-surface.md)
- [Nielsen–Thurston classification of surface homeomorphisms](classification-of-mapping-classes.md)
- [Mapping class group of an orientable surface](mapping-class-group-of-a-surface.md)

## Sources

- Howard A. Masur and Yair N. Minsky, *Geometry of the complex of curves I: Hyperbolicity*, Inventiones Mathematicae 138 (1999), 103–149, [DOI 10.1007/s002220050343](https://doi.org/10.1007/s002220050343), Theorem 1.1 and Proposition 4.6.
- Sebastian Hensel, Piotr Przytycki, and Richard C. H. Webb, *$1$-slim triangles and uniform hyperbolicity for arc graphs and curve graphs*, Journal of the European Mathematical Society (JEMS) 17 (2015), 755–762, [DOI 10.4171/JEMS/517](https://doi.org/10.4171/JEMS/517), Theorem 1.1.
- Brian H. Bowditch, *Tight geodesics in the curve complex*, Inventiones Mathematicae 171 (2008), 281–300, [DOI 10.1007/s00222-007-0081-y](https://doi.org/10.1007/s00222-007-0081-y).
