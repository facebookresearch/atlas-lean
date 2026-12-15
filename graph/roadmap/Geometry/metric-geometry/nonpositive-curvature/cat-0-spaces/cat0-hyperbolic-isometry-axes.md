# Translation axes and minimal displacement set of a hyperbolic CAT(0) isometry

Let $(X, d)$ be a [CAT(0) metric space](is-catzero.md) and let $g \colon X \to X$ be a bijective isometry whose translation length $\ell(g) = \inf_{x \in X} d(x, gx) > 0$ is attained at some point of $X$. Then the minimal displacement set

$$
\min(g) = \{x \in X : d(x, gx) = \ell(g)\}
$$

is a nonempty closed convex subset of $X$ that is the union of pairwise parallel $g$-invariant geodesic lines (bi-infinite isometric embeddings $c \colon \mathbb{R} \to X$, two lines $c, c'$ being parallel when $\sup_{t \in \mathbb{R}} d(c(t), c'(t)) < \infty$) on each of which $g$ acts by translation of length $\ell(g)$, and $\min(g)$ is isometric to the Euclidean ($\ell^2$) product $Y \times \mathbb{R}$ for a CAT(0) metric space $Y$.

## Depends on

- [CAT(0) spaces](is-catzero.md)

## Proof depends on

- [Metric convexity, uniqueness of geodesics, and CN inequality in CAT(0) spaces](../../../geometric-group-theory/cat-0-groups/cat-0-geometry-and-flat-torus/cat-0-comparison-and-metric-convexity.md)

## Expansion

- Prove that in a CAT(0) metric space, every [local geodesic](../../geodesics-in-metric-spaces/local-and-closed-geodesics/is-geodesic-on-with-speed.md) is a global geodesic (Paulin, *Groupes et géométries*, 2026–27, Exercise E.72, solution (2), p. 375).
- Prove that the union of all geodesic lines parallel to a fixed geodesic line $c \colon \mathbb{R} \to X$ in a CAT(0) metric space is isometric to the Euclidean ($\ell^2$) product $Y \times \mathbb{R}$ for a CAT(0) metric space $Y$ (stated without proof in Paulin, *Groupes et géométries*, 2026–27, Section 3.6, Corollary 3.69, p. 340, citing Bridson and Haefliger, Chapter II.2).

## Sources

- Frédéric Paulin, *Groupes et géométries*, Paris-Saclay / Institut Polytechnique de Paris, 2026–27, Section 3.6, Proposition 3.70, p. 341 (<https://www.imo.universite-paris-saclay.fr/~frederic.paulin/notescours/cours_georiem.pdf#page=341>).
