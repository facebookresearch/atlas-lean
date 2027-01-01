# Geodesic bigons in Z^2 and failure of delta-hyperbolicity

In $(\mathbb{Z}^2, d_{\ell_1})$, the geodesic bigon from $(0, 0)$ to $(L, L)$ formed by going East then North ($\gamma_1$) versus North then East ($\gamma_2$) has midpoint $(L, 0)$ on $\gamma_1$ at exact $\ell_1$-distance $L$ from $\gamma_2$ (and distance at least $L$ from every point of $\gamma_2$), proving that $\mathbb{Z}^2$ is not $\delta$-hyperbolic for any $\delta \ge 0$.

**Theorem.** For every integer $L \ge 1$, define two paths of length $2L$ from $(0, 0)$ to $(L, L)$ in the Cayley graph $\operatorname{Cay}(\mathbb{Z}^2, \{a, b\})$ with the $\ell_1$ word metric $d_{\ell_1}$:

- $\gamma_1$: East $L$ steps from $(0, 0)$ to $(L, 0)$, then North $L$ steps from $(L, 0)$ to $(L, L)$;
- $\gamma_2$: North $L$ steps from $(0, 0)$ to $(0, L)$, then East $L$ steps from $(0, L)$ to $(L, L)$.

Then:

1. Both $\gamma_1$ and $\gamma_2$ are geodesic segments of length $2L$ joining $(0, 0)$ to $(L, L)$.

2. The midpoint $p = (L, 0) = \gamma_1(L)$ satisfies $d_{\ell_1}(p, q) \ge L$ for every vertex $q \in \gamma_2$; specifically,

    $$
    d_{\ell_1}\bigl((L, 0), (0, k)\bigr) = L + k \quad (0 \le k \le L),
    \qquad
    d_{\ell_1}\bigl((L, 0), (j, L)\bigr) = 2L - j \quad (0 \le j \le L),
    $$

    so the exact $\ell_1$-distance from $p$ to the geodesic $\gamma_2$ is

    $$
    d_{\ell_1}(p, \gamma_2) = \min_{q \in \gamma_2} d_{\ell_1}(p, q) = L,
    $$

    attained at the two endpoints $(0, 0)$ and $(L, L)$. (In the $\ell_\infty$ metric, $d_{\ell_\infty}(p, q) = L$ identically for every $q \in \gamma_2$.)

3. Consequently, $(\mathbb{Z}^2, d_{\ell_1})$ is not $\delta$-hyperbolic for any $\delta \ge 0$, and $\mathbb{Z}^2$ is not word-hyperbolic.

**Proof.** On $\gamma_1$, each step from $t$ to $t + 1$, for $0 \le t < 2L$, increases $x + y$ by $1$ without decreasing either coordinate, so $d_{\ell_1}(\gamma_1(s), \gamma_1(t)) = |t - s|$ for all $0 \le s, t \le 2L$; the same holds for $\gamma_2$. Evaluating $d_{\ell_1}((L, 0), (0, k)) = |L - 0| + |0 - k| = L + k \ge L$ and $d_{\ell_1}((L, 0), (j, L)) = |L - j| + |0 - L| = 2L - j \ge L$ shows $d_{\ell_1}(p, \gamma_2) = L$. Treating the bigon as a degenerate geodesic triangle with third side the constant geodesic at $(L, L)$, the side $\gamma_1$ is not contained in the $\delta$-neighborhood of $\gamma_2 \cup \{(L, L)\}$ whenever $L > \delta$. Equivalently, for the Gromov four-point inequality with basepoint $w = (0, 0)$ and points $x = (L, 0)$, $y = (0, L)$, $z = (L, L)$, we have $(x \cdot y)_w = \tfrac{1}{2}(L + L - 2L) = 0$ and $(x \cdot z)_w = (y \cdot z)_w = \tfrac{1}{2}(L + 2L - L) = L$, so

$$
\min\bigl((x \cdot z)_w, (y \cdot z)_w\bigr) - (x \cdot y)_w = L.
$$

Choosing $L > \delta$ violates $\delta$-hyperbolicity for every $\delta \ge 0$. Because word-hyperbolicity is independent of the finite generating set, $\mathbb{Z}^2$ is not word-hyperbolic.

**Hypothesis-removal check (hyperbolicity).** Whereas the Cayley graph of $F_2 = \langle a, b \rangle$ has no cycles and every geodesic triangle is a $0$-thin tripod, quotienting by the single commutator $[a, b] = 1$ introduces $4$-cycles that tile flat grid squares of arbitrary side length $L \ge 1$, creating geodesic bigons of unbounded width $L$ and destroying $\delta$-hyperbolicity for every $\delta \ge 0$.

## Background

- [Geodesic triangles in the Cayley tree of F_2 are tripods](f2-cayley-tree-tripod-zero-hyperbolicity.md): the contrasting $0$-hyperbolic geometry before imposing $[a, b] = 1$.

## Depends on

- [The l_1 word metric and exact ball cardinality of Z^2](z2-l1-word-metric-and-ball-cardinality.md)
- [Word-hyperbolic groups](../../hyperbolic-groups/is-hyperbolic.md)
- [Gromov $\delta$-hyperbolic space](../../../metric-geometry/coarse-geometry/gromov-hyperbolic-spaces/is-delta-hyperbolic.md)
- [Geodesic triangles in a hyperbolic space are thin](../../../metric-geometry/coarse-geometry/gromov-hyperbolic-spaces/triangles-thin-2.md)

## Proof depends on

- [The l_1 word metric and exact ball cardinality of Z^2](z2-l1-word-metric-and-ball-cardinality.md)
- [Gromov $\delta$-hyperbolic space](../../../metric-geometry/coarse-geometry/gromov-hyperbolic-spaces/is-delta-hyperbolic.md)
- [Geodesic triangles in a hyperbolic space are thin](../../../metric-geometry/coarse-geometry/gromov-hyperbolic-spaces/triangles-thin-2.md)
- [Hyperbolicity does not depend on the finite generating set](../../hyperbolic-groups/is-delta-hyperbolic-of-is-hyperbolic.md)

## Sources

- Martin R. Bridson and André Haefliger, *Metric Spaces of Non-Positive Curvature*, Grundlehren der mathematischen Wissenschaften 319, Springer, 1999, [DOI 10.1007/978-3-662-12494-9](https://doi.org/10.1007/978-3-662-12494-9), Chapter III.H, Example III.H.1.2.
- Clara Löh, *Geometric Group Theory: An Introduction*, Universitext, Springer, 2017, [DOI 10.1007/978-3-319-72254-2](https://doi.org/10.1007/978-3-319-72254-2), Chapter 7 (Sections 7.1–7.2).
- M. Gromov, *Hyperbolic groups*, in *Essays in Group Theory* (S. M. Gersten, ed.), MSRI Publications 8, Springer, 1987, 75–263, [DOI 10.1007/978-1-4613-9586-7_3](https://doi.org/10.1007/978-1-4613-9586-7_3), Section 2.1.
