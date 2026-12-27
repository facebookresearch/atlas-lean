# Width, perimeter and taking the convex hull

A line projection of a filled Jordan region is an interval. Its width records only the two extreme heights. A point following the boundary must cover their separation in both directions and may spend additional length on detours. The perimeter of a convex body can be read from these widths. For a simple closed curve, replacing the curve by the boundary of its convex hull cannot increase its length.

## Expansion

- Prove that for every nonempty compact plane set $K$ and unit vector $u$, both extrema of $x\mapsto u\cdot x$ are unchanged when $K$ is replaced by its convex hull. In particular, their directional widths agree.
- For a continuous traversal $c:[a,b]\to\mathbb R^2$ with $a<b$ and $c(a)=c(b)$, prove that the total variation of $t\mapsto u\cdot c(t)$ is at least $2w_{c([a,b])}(u)$. Each of the two portions of the loop between a minimum and a maximum contributes at least one width.
- For a rectifiable Jordan boundary traversed once around its filled compact region $F$, identify the projection of $F$ as the interval between the extreme boundary heights. Prove that the boundary length is at least $\pi\mathbb E_u w_F(u)$, where $u$ has uniform angular probability on the unit circle, with equality exactly when $F$ is convex. Establish the two monotone sweeps of the projection interval in the convex case and strict excess variation on an open set of directions in the nonconvex case.
- Justify the passage from the single-cut perimeter estimate to the general polygon comparison, including when an inscribed polygon meets the enclosing Jordan boundary. The comparison for convex bodies uses inscribed polygons; an enclosing square then gives finiteness.
- Establish that a compact convex plane body, meaning a compact convex set with nonempty interior, has perimeter $\pi$ times its mean width. Deduce perimeter monotonicity under inclusion for these bodies. In contrast, the simple star-shaped polygon with sixteen equally spaced vertex directions and alternating radii $1$ and $1/4$ lies in the unit disc, but each side has length at least $1-1/4$, so its perimeter is at least $12>2\pi$.
- Prove the convex-hull perimeter bound for a simple closed plane curve (Exercise 2.16).
- For any continuous closed plane traversal $c:[a,b]\to\mathbb R^2$ whose trace has a convex hull $H$ with nonempty interior, deduce $\operatorname{per}(H)\le L(c)$ from compactness of the hull, unchanged directional width, the convex perimeter formula, and the lower bound on projected variation together with the directional length identity. Here $L(c)$ is the traversal length, possibly infinite. The projected variation counts repeated visits and requires no boundary order for visits to extreme points.

## Depends on

- [Convex set](../../../../convex-geometry/convex-set.md)
- [Directional width](../../../../discrete-geometry/packings-and-coverings/universal-planar-covers/lebesgue-s-universal-covering-problem/width-and-minimal-covers/directional-width.md)
- [Length seen from a random direction](directional-variation.md)
- [Convex hull of a compact set is compact](../../../../convex-geometry/exposed-and-extreme-faces/straszewicz-s-theorem/convex-hull-of-compact.md)

## Proof depends on

- [Perimeter of a convex polygon inside a Jordan region](enclosed-convex-polygon-perimeter.md)
- [Perimeter of a convex body inside a Jordan region](enclosed-convex-body-perimeter.md)
- [A compact convex plane body has rectifiable boundary](convex-boundary-rectifiable.md)

## Sources

- Anton Petrunin and Sergio Zamora Barrera, [*What is differential geometry?: curves and surfaces*, v7](https://arxiv.org/pdf/2012.11814v7), §2E, Proposition 2.13 through Exercise 2.16, pp. 20–21; §2F, Exercise 2.18, p. 23; semisolutions to 2.16 (including the change of visiting order) and 2.18, p. 187.
- D. H. Fremlin, [*Measure Theory*, vol. 4, ch. 47](https://www1.essex.ac.uk/maths/people/fremlin/chap47.pdf), §475S, pp. 83–84 (Cauchy’s perimeter theorem). In the plane the projection onto the line perpendicular to the normal has length equal to the width along that line.
