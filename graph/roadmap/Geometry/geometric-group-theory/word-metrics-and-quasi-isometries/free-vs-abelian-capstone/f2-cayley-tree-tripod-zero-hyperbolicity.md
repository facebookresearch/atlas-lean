# Geodesic triangles in the Cayley tree of F_2 are tripods

In the $4$-regular Cayley tree $\operatorname{Cay}(F_2, \{a, b\})$ with its word metric, every geodesic triangle $\Delta(x, y, z)$ on vertices is a tripod with a unique median vertex $m$ lying on all three sides, so every side is contained in the union of the other two ($0$-thinness and $0$-hyperbolicity).

**Theorem.** Let $T = \operatorname{Cay}(F_2, \{a, b\})$ be the $4$-regular Cayley tree of $F_2 = \langle a, b \rangle$ equipped with its vertex word metric $d$. For every triple of vertices $x, y, z \in F_2$:

1. Each pair of vertices is joined by a unique discrete geodesic segment $[x, y]$, $[y, z]$, $[z, x]$ in $T$.

2. There is a unique **median vertex** $m \in [x, y] \cap [y, z] \cap [z, x]$ such that the geodesic triangle decomposes as a tripod of three internally disjoint geodesic segments meeting only at $m$:

    $$
    [x, y] = [x, m] \cup [m, y],
    \qquad
    [y, z] = [y, m] \cup [m, z],
    \qquad
    [z, x] = [z, m] \cup [m, x].
    $$

3. The Gromov product satisfies $(y \cdot z)_x = d(x, m)$, and every side of $\Delta(x, y, z)$ is contained in the union of the other two sides:

    $$
    [x, y] \subseteq [y, z] \cup [z, x],
    $$

    with the symmetric inclusions for $[y, z]$ and $[z, x]$. Thus $(F_2, d)$ (and the geometric realization of $T$, where any three points span a unique minimal tripod subtree) is $0$-slim and $0$-hyperbolic.

**Proof.** Left translation by $x^{-1}$ is an isometry of $T$, so we may assume $x = 1$. Represent $y$ and $z$ by their unique reduced words $w_y$ and $w_z$ over $\{a, a^{-1}, b, b^{-1}\}$, and let $w_m$ be their longest common prefix, representing a vertex $m \in F_2$. Then $w_y = w_m u$ and $w_z = w_m v$ where $u$ and $v$ have no common initial letter, so $u^{-1} v$ is reduced with no cancellation at the join. The unique reduced paths $[1, y]$, $[1, z]$, and $[y, z]$ therefore pass through $m$ and satisfy $[1, y] = [1, m] \cup [m, y]$, $[1, z] = [1, m] \cup [m, z]$, and $[y, z] = [y, m] \cup [m, z]$, with $d(y, z) = |u| + |v| = d(y, m) + d(m, z)$. Any vertex in $[1, y] \cap [1, z] \cap [y, z]$ must be a common prefix of $w_y$ and $w_z$ not strictly shorter than $w_m$, hence equals $m$. Finally, $[1, m] \subseteq [1, z]$ and $[m, y] \subseteq [y, z]$ give $[1, y] \subseteq [1, z] \cup [y, z]$, and $(y \cdot z)_1 = \tfrac{1}{2}(d(1, y) + d(1, z) - d(y, z)) = d(1, m)$.

## Background

- [Free groups are $0$-hyperbolic](../../hyperbolic-groups/free-group-is-delta-hyperbolic-zero.md): general free groups of arbitrary rank are $0$-hyperbolic.

## Depends on

- [Cayley graph path metric and word metric equivalence](../cayley-graphs-and-ends/cayley-graph-path-metric-and-word-metric.md)
- [The Cayley graph of a free group with respect to a free basis is a tree](../../../../GroupTheory/free-groups/free-groups-and-actions-on-trees/cayley-graph-of-a-free-group-is-a-tree.md)
- [Thin geodesic triangles](../../../metric-geometry/coarse-geometry/gromov-hyperbolic-spaces/triangles-thin.md)

## Proof depends on

- [Cayley graph path metric and word metric equivalence](../cayley-graphs-and-ends/cayley-graph-path-metric-and-word-metric.md)
- [The Cayley graph of a free group with respect to a free basis is a tree](../../../../GroupTheory/free-groups/free-groups-and-actions-on-trees/cayley-graph-of-a-free-group-is-a-tree.md)
- [Reduced-word normal form of an element of a free group](../../../../GroupTheory/free-groups/reduced-words-and-normal-forms/normal-form-for-free-groups.md)

## Sources

- Martin R. Bridson and André Haefliger, *Metric Spaces of Non-Positive Curvature*, Grundlehren der mathematischen Wissenschaften 319, Springer, 1999, [DOI 10.1007/978-3-662-12494-9](https://doi.org/10.1007/978-3-662-12494-9), Chapter III.H, Example III.H.1.2 and Proposition III.H.1.17.
- Clara Löh, *Geometric Group Theory: An Introduction*, Universitext, Springer, 2017, [DOI 10.1007/978-3-319-72254-2](https://doi.org/10.1007/978-3-319-72254-2), Chapter 7 (Sections 7.1–7.2).
