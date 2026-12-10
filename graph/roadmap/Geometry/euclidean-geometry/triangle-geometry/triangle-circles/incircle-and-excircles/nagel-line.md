# The Nagel line

Let $A$, $B$, $C$ be affinely independent points of a two-dimensional real Euclidean affine space, so that $ABC$ is a nondegenerate triangle. Write $|XY|$ for the distance between points $X$ and $Y$, $\angle XYZ \in [0, \pi]$ for the unoriented angle at $Y$ between distinct points $X \ne Y \ne Z$, and $a = |BC|$, $b = |CA|$, $c = |AB|$ for the side lengths. Let $s = (a + b + c)/2$ be the semiperimeter. For each vertex, let the excircle opposite it touch the opposite side at $E_A$, $E_B$, $E_C$ respectively; the excircle opposite $A$ is the circle tangent to the three side lines whose center lies on the internal bisector of the angle at $A$ and on the other side of the line $BC$ from $A$, and similarly for $B$ and $C$. Let $N$ be the point where the lines $AE_A$ and $BE_B$ meet, let $I$ be the incenter, the center of the circle tangent to the three side lines that lies in the interior of the triangle, and let $G = (A + B + C)/3$ be the centroid. Then

$$
N = \frac{(s - a) A + (s - b) B + (s - c) C}{s}, \qquad I = \frac{a A + b B + c C}{2 s},
$$

so $N$ also lies on the line $CE_C$, and

$$
N - G = 2 (G - I).
$$

So $I$, $G$ and $N$ lie on one line, the Nagel line, with $G$ on the segment $IN$ and $|GN| = 2 |IG|$. The lines $AE_A$ and $BE_B$ do meet, since they join vertices to interior points of the opposite sides. The three points coincide exactly when $I = G$, which happens exactly for an equilateral triangle; otherwise they are distinct.

Yiu gives the two barycentric coordinate triples, $(s - a : s - b : s - c)$ for the Nagel point and $(a : b : c)$ for the incenter (§3.1.1, §3.2.2), and Johnson proves the collinearity with $|GN| = 2|IG|$ (§361); the vector identity is the computation $3G - 2I = N$ from the coordinates.

## Proof sketch

The excircle tangent lengths put $E_A$ at $((s - b) B + (s - c) C)/a$, and similarly for $E_B$ and $E_C$, so the point given by the formula lies on all three lines, and in particular it is the common point $N$ of the first two. The angle bisector theorem puts the foot of the bisector from $A$ at $(b B + c C)/(b + c)$, which gives the barycentric coordinates $a : b : c$ of the incenter. The identity is then $3G - 2I = N$.

## Depends on

None among the graph's pages: the statement uses only the excircles, their touch points, the incenter and the centroid, defined in its opening.

## Proof depends on

- [Tangent lengths of an excircle](excircle-tangent-lengths.md)
- [Angle bisector theorem](../../sides-and-angles/angle-bisector-theorem/angle-bisector-theorem.md)

## Sources

- Roger A. Johnson, *Modern Geometry: An Elementary Treatise on the Geometry of the Triangle and the Circle*, Houghton Mifflin, Boston, 1929, §361, p. 225, https://archive.org/details/bwb_P9-AFM-481.
- Paul Yiu, *Introduction to the Geometry of the Triangle*, lecture notes, Florida Atlantic University, version 13.0411, April 2013, §3.1.1, Example 2, and §3.2.2, pp. 25 and 30, https://web.archive.org/web/20230418101349/http://math.fau.edu/Yiu/YIUIntroductionToTriangleGeometry130411.pdf.
- Wikipedia, *Nagel point*, revision 1338623414, sections on the relation to other triangle centers and on barycentric coordinates, https://en.wikipedia.org/w/index.php?title=Nagel_point&oldid=1338623414.
- Wikipedia, *Incircle and excircles*, revision 1373073045, section on barycentric coordinates of the incenter, https://en.wikipedia.org/w/index.php?title=Incircle_and_excircles&oldid=1373073045.
