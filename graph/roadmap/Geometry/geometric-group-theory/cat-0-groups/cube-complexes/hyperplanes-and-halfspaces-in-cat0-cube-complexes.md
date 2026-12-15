# Hyperplanes and halfspaces in CAT(0) cube complexes

In a finite-dimensional $\mathrm{CAT}(0)$ cube complex $X$, every hyperplane $H$ (a connected component of glued midcubes) is an embedded convex $\mathrm{CAT}(0)$ cube complex that separates $X$ into exactly two convex halfspaces $H^+$ and $H^-$, and the combinatorial distance between vertices equals the number of hyperplanes separating them.

Let $X$ be a finite-dimensional $\mathrm{CAT}(0)$ cube complex. A **midcube** of a $k$-cube $[0, 1]^k$ ($k \ge 1$) is a codimension-$1$ slice obtained by fixing one coordinate to $\tfrac{1}{2}$. Defining two edges of $X$ to be elementary-parallel when they are opposite sides of a common $2$-cube generates an equivalence relation on $1$-cells; a **hyperplane** $H$ is the union of all midcubes dual to one equivalence class of edges, and its **carrier** $N(H)$ is the union of all closed cubes intersecting $H$.

**Theorem (Sageev, 1995).** Let $X$ be a finite-dimensional $\mathrm{CAT}(0)$ cube complex and let $H$ be any hyperplane of $X$.

1. (**Embeddedness and convexity.**) $H$ does not self-intersect: each cube of $X$ contains at most one midcube of $H$, $H$ is itself a $\mathrm{CAT}(0)$ cube complex of dimension strictly smaller than $\dim X$, and both $H$ and its carrier $N(H) \cong H \times [0, 1]$ are convex in the $\mathrm{CAT}(0)$ metric on $X$.

2. (**Separation into convex halfspaces.**) The complement $X \setminus H$ has exactly two connected components $H^+$ and $H^-$ (the **halfspaces** bounded by $H$), each convex in $X$.

3. (**Wall-metric identity.**) For any two vertices $u, v \in X^{(0)}$, the graph distance $d_{X^{(1)}}(u, v)$ in the $1$-skeleton $X^{(1)}$ equals the exact number of hyperplanes separating $u$ from $v$:

    $$
    d_{X^{(1)}}(u, v) = \bigl|\{H \text{ hyperplane of } X : H \text{ separates } u \text{ and } v\}\bigr|,
    $$

    and a combinatorial edge path in $X^{(1)}$ is a geodesic if and only if it crosses no hyperplane twice.

## Expansion

Decompose Sageev's proof (1995, Section 4) into:

1. **Disk diagrams and minimal-area cancellation**: dual curves to hyperplanes in minimal-area square van Kampen diagrams over a $\mathrm{CAT}(0)$ cube complex cannot form monogons or bigons (using Gromov's flag-link condition to eliminate innermost corners).
2. **Embeddedness and $\mathrm{CAT}(0)$ convexity of $H$ and $N(H)$**: absence of self-intersection (Theorem 4.10) and verification that vertex links of $H$ inherit flagness from $X$.
3. **Two-component separation and wall metric**: simple connectivity of $X$ together with the product collar $N(H) \cong H \times [0, 1]$ implies $X \setminus H$ has exactly two components, and disk-diagram reduction gives the exact crossing-number identity (Theorem 4.13).

## Depends on

- [Metric cube complexes and Gromov's link condition](metric-cube-complex-and-gromov-link-condition.md)
- [CAT(0) space](../../../metric-geometry/nonpositive-curvature/cat-0-spaces/is-catzero.md)

## Proof depends on

- [Metric cube complexes and Gromov's link condition](metric-cube-complex-and-gromov-link-condition.md)
- [Metric convexity, uniqueness of geodesics, and CN inequality in CAT(0) spaces](../cat-0-geometry-and-flat-torus/cat-0-comparison-and-metric-convexity.md)

## Sources

- Michah Sageev, *Ends of group pairs and non-positively curved cube complexes*, Proceedings of the London Mathematical Society (3) 71 (1995), 585–617, [DOI 10.1112/plms/s3-71.3.585](https://doi.org/10.1112/plms/s3-71.3.585), Section 4 (Theorems 4.10 and 4.13).
- Daniel T. Wise, *The Structure of Groups with a Quasiconvex Hierarchy*, Annals of Mathematics Studies 209, Princeton University Press, 2021, [publisher catalog](https://press.princeton.edu/books/paperback/9780691170442/the-structure-of-groups-with-a-quasiconvex-hierarchy), Chapter 2.
