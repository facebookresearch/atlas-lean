# Width, perimeter and taking the convex hull

A line projection of a filled Jordan region is an interval. Its width records only the two extreme heights. A point following the boundary must cover their separation in both directions and may spend additional length on detours. The perimeter of a convex body can be read from these widths. For a simple closed curve, replacing the curve by the boundary of its convex hull cannot increase its length.

## Expansion

- For a nonempty compact plane set $K$ and $u\in S^1$, the maximum and minimum of $u\cdot x$ do not change on passing from $K$ to its convex hull. Thus the two sets have the same directional width $w_K(u)$.
- For a continuous closed traversal $c$, the variation of $u\cdot c$ is at least $2w_{c([a,b])}(u)$: the two portions between a maximum and a minimum each account for at least one width.
- For a rectifiable Jordan boundary traversed once, enclosing the compact region $F$, its length is at least $\pi\mathbb E_u w_F(u)$, with equality precisely when $F$ is convex. The average uses uniform angular probability. A convex boundary sweeps the projection interval monotonically once each way; a nonconvex indentation gives extra variation for an open set of directions.
- A convex polygon contained in a compact Jordan region has perimeter no greater than the length of the enclosing Jordan boundary. The comparison extends to any compact convex body contained there, by inscribing polygons in its boundary; in particular an enclosing square gives finiteness of the convex perimeter.
- For compact convex plane bodies (compact convex sets with interior), perimeter equals $\pi$ times mean width. Inclusion therefore orders their perimeters; the same implication fails for Jordan regions. For example, take a polygon with sixteen vertices alternating in radius between $1$ and $1/4$ at equally spaced angles (a simple star-shaped polygon, not convex). Its region is in the unit disc, but its perimeter is at least $16(1-1/4)>2\pi$.
- For a simple closed plane curve, the perimeter of its convex hull is no greater than the length of the curve (Exercise 2.16).

The follow-up to that exercise asks what happens without simplicity. Here is a deduction from the projection formulas. Let $c$ be any continuous closed plane traversal whose trace has convex hull $H$ with **nonempty interior**. Then $H$ is a compact convex body and $w_H=w_{c([a,b])}$. Hence $\operatorname{per}(H)=\pi\mathbb E_u w_H(u)\le (\pi/2)\mathbb E_u L(u\cdot c)=L(c)$. This uses the variation of the traversal, including repeated visits; it does not assume that the path visits extreme points in boundary order.

## Depends on

- [Convex set](../../../../convex-geometry/convex-set.md)
- [Directional width](../../../../discrete-geometry/packings-and-coverings/universal-planar-covers/lebesgue-s-universal-covering-problem/width-and-minimal-covers/directional-width.md)
- [Length seen from a random direction](directional-variation.md)
- [Convex hull of a compact set is compact](../../../../convex-geometry/exposed-and-extreme-faces/straszewicz-s-theorem/convex-hull-of-compact.md)

## Sources

- Anton Petrunin and Sergio Zamora Barrera, [*What is differential geometry?: curves and surfaces*, v7](https://arxiv.org/pdf/2012.11814v7), §2E, Proposition 2.13 through Exercise 2.16, pp. 20–21; §2F, Exercise 2.18, p. 23; semisolutions to 2.16 (including the change of visiting order) and 2.18, p. 187.
- D. H. Fremlin, [*Measure Theory*, vol. 4, ch. 47](https://www1.essex.ac.uk/maths/people/fremlin/chap47.pdf), §475S, pp. 83–84 (Cauchy’s perimeter theorem). In the plane the projection onto the line perpendicular to the normal has length equal to the width along that line.
