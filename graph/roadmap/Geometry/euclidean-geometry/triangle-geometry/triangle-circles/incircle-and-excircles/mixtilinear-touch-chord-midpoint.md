# The incenter bisects the mixtilinear touch chord

Let $A$, $B$, $C$ be affinely independent points of a two-dimensional real Euclidean affine space, so that $ABC$ is a nondegenerate triangle. Write $|XY|$ for the distance between points $X$ and $Y$, $\angle XYZ \in [0, \pi]$ for the unoriented angle at $Y$ between distinct points $X \ne Y \ne Z$, and $a = |BC|$, $b = |CA|$, $c = |AB|$ for the side lengths. Let $\Gamma$ be the circumcircle and $I$ the incenter. Let $\omega$ be a circle tangent to the segment $AB$ at a point $X$ and to the segment $AC$ at a point $Y$, with $X \ne A \ne Y$, and internally tangent to $\Gamma$; such a circle is an $A$-mixtilinear incircle, and Yiu constructs one (§1.4). Then

$$
I = \frac{X + Y}{2}.
$$

It also yields a construction of the mixtilinear incircle: $X$ and $Y$ are the points where the perpendicular to $AI$ at $I$ meets $AB$ and $AC$.

## Proof sketch

Let $T$ be the point of tangency of $\omega$ and $\Gamma$. The homothety at $T$ that maps $\omega$ to $\Gamma$ maps $X$ and $Y$ to the midpoints $P$ and $Q$ of the arcs $AB$ and $AC$ not containing the other vertex, and $CI$ and $BI$ pass through $P$ and $Q$ (the inscribed angle theorem, in Mathlib in oriented form, listed in the [triangle geometry reading guide](../../reading-guide.md)). Pascal's theorem for the hexagon $BACPTQ$ inscribed in $\Gamma$ makes $X$, $I$, $Y$ collinear; since $|AX| = |AY|$ and $AI$ bisects the angle $XAY$, $I$ is the midpoint of $XY$.

## Expansion

Statement prerequisites:

None among the graph's pages: the statement uses only the circumcircle and the incenter, which it names, and a circle tangent to two sides and to the circumcircle, which it defines.

Proof prerequisites:

- [Pascal's theorem in an affine plane](../../../circles-and-conics/pascal-s-and-pappus-s-hexagon-theorems/pascal-theorem.md)

## Sources

- Paul Yiu, *Introduction to the Geometry of the Triangle*, lecture notes, Florida Atlantic University, version 13.0411, April 2013, §1.4, p. 12, https://web.archive.org/web/20230418101349/http://math.fau.edu/Yiu/YIUIntroductionToTriangleGeometry130411.pdf.
- Yufei Zhao, *Lemmas in Euclidean Geometry*, IMO training notes, 2007, Lemma 5 (I is the midpoint of the touch-chord of the mixtilinear incircles), https://yufeizhao.com/olympiad/geolemmas.pdf.
- Wikipedia, *Mixtilinear incircles of a triangle*, revision 1318883785, sections on existence and uniqueness and on Verrier's lemma, https://en.wikipedia.org/w/index.php?title=Mixtilinear_incircles_of_a_triangle&oldid=1318883785.
