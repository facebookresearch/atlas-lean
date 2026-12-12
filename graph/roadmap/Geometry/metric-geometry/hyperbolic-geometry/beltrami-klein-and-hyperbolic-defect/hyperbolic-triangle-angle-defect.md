# Area of a hyperbolic triangle equals its angle defect

A geodesic triangle in the hyperbolic plane, with vertices allowed at infinity, has area $\pi - (\alpha + \beta + \gamma)$, where $\alpha, \beta, \gamma$ are its angles and an ideal vertex has angle $0$; so the area is positive, at most $\pi$, and the angle sum is less than $\pi$.

Let $\mathbb{H} = \{z \in \mathbb{C} : \operatorname{Im} z > 0\}$ be the upper half-plane with the hyperbolic metric $ds^2 = (dx^2 + dy^2) / y^2$ ($z = x + iy$), of constant curvature $-1$, and hyperbolic area $\mu(A) = \int_A dx \, dy / y^2$ for Borel $A \subseteq \mathbb{H}$. Its geodesic lines are the open vertical half-lines $\{\operatorname{Re} z = c\}$ and the open semicircles centred on $\mathbb{R}$; their endpoints lie in the boundary at infinity $\partial \mathbb{H} = \mathbb{R} \cup \{\infty\}$.

Let $A, B, C$ be three distinct points of $\overline{\mathbb{H}} = \mathbb{H} \cup \partial \mathbb{H}$ that do not all lie in the closure of one geodesic line (a nondegenerate triple; three distinct ideal points always qualify). Any two distinct points of $\overline{\mathbb{H}}$ are joined by a unique geodesic segment, ray or line, and the three sides bound a closed region $\Delta \subseteq \mathbb{H}$, the **geodesic triangle** with vertices $A, B, C$. The angle at a vertex in $\mathbb{H}$ is the angle in $(0, \pi)$ between the tangent vectors of its two sides there (the hyperbolic angle, which equals the Euclidean angle because the metric is conformal); the angle at a vertex in $\partial \mathbb{H}$ is $0$. If $\alpha, \beta, \gamma$ are the angles at $A, B, C$, then

$$\mu(\Delta) = \pi - (\alpha + \beta + \gamma).$$

In particular $0 < \mu(\Delta) \le \pi$, $\alpha + \beta + \gamma < \pi$, and $\mu(\Delta) = \pi$ exactly when all three vertices are ideal.

## Remarks

Since isometries preserve area and angles, the same formula holds for geodesic triangles in every model of the hyperbolic plane; for the Poincaré disc this uses the Cayley transform $z \mapsto (z - i)/(z + i)$, an isometry from $\mathbb{H}$ onto the disc (Katok, Chapter 1).

## Expansion

This node is to be broken down. The proof reduces every triangle, by an isometry, to the configurations of the existing upper half-plane area pages, and needs the following prerequisites, each on its own page.

1. **Möbius isometries.** $\operatorname{PSL}(2, \mathbb{R})$ acts on $\mathbb{H}$ by $z \mapsto (az + b)/(cz + d)$ through orientation-preserving isometries of the hyperbolic metric that preserve hyperbolic area, angles and the set of geodesic lines, and extend continuously to $\partial \mathbb{H} = \mathbb{R} \cup \{\infty\}$ (Katok, Chapter 1).
2. **Moving a vertex to $\infty$.** For every point of $\partial \mathbb{H}$ there is such an isometry sending it to $\infty$; for a finite vertex, one sends the ideal endpoint of an extended side to $\infty$ instead.
3. **Decomposition.** A triangle with at most two ideal vertices is the difference of two triangles with a vertex at $\infty$, whose areas the existing pages compute; area is additive on such decompositions, and the angles of the pieces add up to those of the original triangle.
4. **Nondegeneracy.** Three distinct points of $\overline{\mathbb{H}}$ not on one closed geodesic bound a region with nonempty interior, which gives $\mu(\Delta) > 0$.

## Depends on

None.

## Proof depends on

- [Triangles with a vertex at `∞`](../hyperbolic-metric-and-area-on-the-upper-half-pla/volume-region-above-semicircle-height-co.md)
- [Ideal triangles with a vertex at `∞` have area `π`](../hyperbolic-metric-and-area-on-the-upper-half-pla/volume-region-above-semicircle-height.md)
- [Triangles with a vertical side to the right of the opposite vertex](../hyperbolic-metric-and-area-on-the-upper-half-pla/volume-triangle-of-vertical-side.md)
- [The angles of a triangle with a vertex at `∞`](../hyperbolic-metric-and-area-on-the-upper-half-pla/angle-i-tangent-semicircle.md)

## Sources

- R. Penrose, *The Road to Reality: A Complete Guide to the Laws of the Universe*, Jonathan Cape, 2004, §2.4 (the area of a hyperbolic triangle as its angle defect) and §18.4.
- S. Katok, *Fuchsian Groups*, Chicago Lectures in Mathematics, University of Chicago Press, 1992, §1.4 (the Gauss–Bonnet formula for hyperbolic triangles, including triangles with vertices at infinity).
- A. F. Beardon, *The Geometry of Discrete Groups*, Graduate Texts in Mathematics 91, Springer, 1983, Chapter 7 (hyperbolic triangles and their areas).
- J. G. Ratcliffe, *Foundations of Hyperbolic Manifolds*, 3rd ed., Graduate Texts in Mathematics 149, Springer, 2019 (area of hyperbolic triangles).
