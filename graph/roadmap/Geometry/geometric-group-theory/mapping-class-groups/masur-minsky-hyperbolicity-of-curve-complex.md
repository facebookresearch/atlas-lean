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

1. **General guessing-geodesics criterion.** For a connected graph with a connected path assigned to each pair of vertices, derive a uniform hyperbolicity bound from a uniform bound on the diameter of paths joining adjacent vertices and a uniform bound on the distance from every vertex on every chosen triangle side to the union of the other two sides.
2. **Uniform 7-centred triangles in the arc graph.** Establish the simultaneous choice of nearby vertices on the three unicorn sides, the subpath property with its exception for a two-edge segment whose endpoints are adjacent, and the iterated slimness estimate. Use these to bound the distance from unicorn vertices to an arc-graph geodesic with the same endpoints by 6, then obtain a vertex within distance 7 of all three geodesic sides (Hensel–Przytycki–Webb, arXiv:1301.5577v1, Lemmas 3.4–3.5 and 4.3, Proposition 4.2, and the proof of Theorem 1.2).
3. **Passage to 17-centred triangles in the curve graph.** Refine the 2-Lipschitz retraction estimate for paths with curve endpoints and use it to compare curve-graph geodesics with unicorn paths in the arc-and-curve graph. Convert the resulting distance estimates to a 17-centre in the curve graph for surfaces with boundary. For a closed surface, account separately for the 1-Lipschitz retraction obtained by forgetting a puncture (Hensel–Przytycki–Webb, arXiv:1301.5577v1, Remark 5.1 and the proof of Theorem 1.1).
4. **Positive translation length of pseudo-Anosov elements.** Decompose the nested train-track argument that turns carrying of the forward-attracting measured lamination into a surface-dependent lower bound $d_{\mathcal C}(\alpha,f^k(\alpha))\ge c(S)|k|$ for every curve vertex $\alpha$, every pseudo-Anosov $f$, and every $k\in\mathbb Z$, with $c(S)>0$. Account for the diagonal extensions and the step from nested carrying regions to graph distance. Masur–Minsky's Proposition 3.6 in arXiv:math/9804098v2 treats non-sporadic surfaces; the once-punctured torus and four-punctured sphere require a separate argument.

## Depends on


- [Harvey's curve complex of a surface](curve-complex-of-a-surface.md)
- [Nielsen–Thurston classification of surface homeomorphisms](classification-of-mapping-classes.md)
- [Gromov $\delta$-hyperbolic space](../../../Geometry/metric-geometry/coarse-geometry/gromov-hyperbolic-spaces/is-delta-hyperbolic.md)
- [Mapping class group of an orientable surface](mapping-class-group-of-a-surface.md)

## Proof depends on


- [Harvey's curve complex of a surface](curve-complex-of-a-surface.md)
- [Nielsen–Thurston classification of surface homeomorphisms](classification-of-mapping-classes.md)
- [Mapping class group of an orientable surface](mapping-class-group-of-a-surface.md)
- [The arc-and-curve graph of a surface](arc-and-curve-graph-of-a-surface.md)
- [Unicorn paths in the arc graph](unicorn-paths.md)
- [Unicorn triangles are 1-slim](unicorn-triangle-slimness.md)
- [A 2-Lipschitz retraction onto the curve graph](arc-and-curve-graph-retraction.md)

## Sources

- Howard A. Masur and Yair N. Minsky, *Geometry of the complex of curves I: Hyperbolicity*, Inventiones Mathematicae 138 (1999), 103–149, [DOI 10.1007/s002220050343](https://doi.org/10.1007/s002220050343), Theorem 1.1 and Proposition 4.6.
- Sebastian Hensel, Piotr Przytycki, and Richard C. H. Webb, *$1$-slim triangles and uniform hyperbolicity for arc graphs and curve graphs*, Journal of the European Mathematical Society (JEMS) 17 (2015), 755–762, [DOI 10.4171/JEMS/517](https://doi.org/10.4171/JEMS/517), Theorem 1.1.
- Brian H. Bowditch, *Tight geodesics in the curve complex*, Inventiones Mathematicae 171 (2008), 281–300, [DOI 10.1007/s00222-007-0081-y](https://doi.org/10.1007/s00222-007-0081-y).
