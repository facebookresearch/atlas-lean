# Fuchsian groups and Dirichlet fundamental polygons

A Fuchsian group is a discrete subgroup $\Gamma \le \mathrm{PSL}_2(\mathbb{R})$ acting on the hyperbolic plane by Möbius transformations; the Dirichlet polygon $D_p(\Gamma)$ centered at a point $p$ is the set of points at least as close to $p$ as to every other point of its orbit.

Let $\mathrm{PSL}_2(\mathbb{R}) = \mathrm{SL}_2(\mathbb{R}) / \{\pm I\}$ act on the upper half-plane $\mathbb{H}^2 = \{z \in \mathbb{C} : \operatorname{Im}(z) > 0\}$ by orientation-preserving hyperbolic isometries $z \mapsto \frac{az + b}{cz + d}$.

**Definition (Fuchsian group and Dirichlet polygon).**

1. A **Fuchsian group** is a discrete subgroup $\Gamma \le \mathrm{PSL}_2(\mathbb{R})$.
2. A nontrivial element $\gamma = \pm A \in \mathrm{PSL}_2(\mathbb{R})$ is **elliptic** if $|\operatorname{tr}(A)| < 2$, **parabolic** if $|\operatorname{tr}(A)| = 2$, and **hyperbolic** if $|\operatorname{tr}(A)| > 2$.
3. For a point $p \in \mathbb{H}^2$ fixed by no nontrivial element of $\Gamma$, the **Dirichlet polygon** centered at $p$ is

    $$
    D_p(\Gamma) = \bigl\{z \in \mathbb{H}^2 : d_{\mathbb{H}^2}(z, p) \le d_{\mathbb{H}^2}(z, \gamma(p)) \text{ for all } \gamma \in \Gamma\bigr\}.
    $$

## Depends on

- [Subgroup](../../../../GroupTheory/group-basics/subgroup.md)
- [Ideal Polygon](../../../../Geometry/metric-geometry/hyperbolic-geometry/hyperbolic-metric-and-area-on-the-upper-half-pla/ideal-polygon.md)

## Proof depends on

None.

## Sources

- Svetlana Katok, *Fuchsian Groups*, Chicago Lectures in Mathematics, University of Chicago Press, 1992, ISBN 978-0-226-42583-2, Chapters 2 and 3.
- Alan F. Beardon, *The Geometry of Discrete Groups*, Graduate Texts in Mathematics 91, Springer, 1983, [DOI 10.1007/978-1-4612-1146-4](https://doi.org/10.1007/978-1-4612-1146-4), Chapter 9.
