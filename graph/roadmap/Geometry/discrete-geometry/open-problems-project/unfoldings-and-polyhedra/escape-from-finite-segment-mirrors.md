# Escape from finite segment mirrors

**Question as posed (TOPP 31).** Is there a finite family of pairwise disjoint closed segments in the plane and a point off them such that every ray from the point stays forever inside the convex hull of the segments? The segments act as two-sided mirrors that reflect specularly on their relative interiors.

Precisely, take finitely many pairwise disjoint closed segments of positive length, the *mirrors*, and a point $o$ on none of them. Let $H$ be the [convex hull](../../../../ComputerScience/computational-geometry/convex-hull-algorithms/convex-hull-of-a-finite-planar-point-set.md) of the endpoints of the mirrors. It is also the convex hull of the mirrors.

The *light path* from $o$ in the direction of a unit vector $u$ starts at $o$ and moves at unit speed, first in the direction $u$. When it arrives with direction $v$ at a point of a mirror that is not an endpoint, it leaves in the direction $\rho_w(v)$, the [reflection](../../../polygon-geometry/polygons/illumination-of-mirrored-rooms/reflect-in-line.md) of $v$ in the line spanned by the direction $w$ of the mirror. It changes direction nowhere else. So it goes straight on through an endpoint. It also goes straight on along a mirror that it meets lengthwise, since then $\rho_w(v)=v$. A light path changes direction only finitely many times in any bounded time, so it is defined for all times $t\ge0$.

The question asks whether there are such mirrors and such a point $o$ for which the light path in every direction $u$ stays in $H$, boundary included, at all times $t\ge0$. Every direction counts, not almost every direction. Only families of at least two mirrors that do not all lie on one line matter.

## Depends on

- [Convex hull of a finite planar point set](../../../../ComputerScience/computational-geometry/convex-hull-algorithms/convex-hull-of-a-finite-planar-point-set.md)
- [Reflection of a vector in a line](../../../polygon-geometry/polygons/illumination-of-mirrored-rooms/reflect-in-line.md): the change of direction at a mirror interior.

## Proof depends on

The question does not assume an answer.

## Sources

- [The Open Problems Project, problem 31](https://topp.openproblem.net/p31).
