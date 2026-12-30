# Signed turn of a simple plane boundary with corners

Traverse a simple closed curve once in the oriented Euclidean plane. Suppose it consists of finitely many regular smooth ($C^\infty$) arcs, each with nonzero velocity up to both ends, and that no two consecutive forward unit tangents are opposite. On a smooth piece count $\int k\,ds$, with curvature signed to the left. At each joint count the principal signed angle in $(-\pi,\pi)$ from the incoming to the outgoing tangent. The last arc meets the first on exactly the same footing: a corner there contributes even if the parameter interval was cut there. These contributions add to a **real** number. It is $2\pi$ if the bounded region is on the left, and $-2\pi$ if it is on the right. For a traversal with interior on the left, a corner of interior angle $\beta$ contributes $\pi-\beta$, which is negative at a reflex corner.

## Depends on


- [Signed bending and the change of tangent angle on an arc](bending-at-arbitrary-speed.md)
- [Simple polygons](../../../../../ComputerScience/computational-geometry/polygons-and-triangulations/simple-polygons.md)
- [Total signed curvature of a cyclic chain of smooth arcs](cyclic-signed-curvature.md)

## Proof depends on


- [Interior and exterior of a simple polygon](../../../../../ComputerScience/computational-geometry/polygons-and-triangulations/jordan-curve-theorem-for-polygons.md)
- [Triangulating a simple polygon](../../../../../ComputerScience/computational-geometry/polygons-and-triangulations/triangulation-theorem-for-simple-polygons.md)
- [Signed bending through the chord direction](signed-bending-via-chord.md)
- [Signed vertex turn with incoming and outgoing chord errors](signed-vertex-turn-with-chord-errors.md)

## Expansion

- Show that every sufficiently fine inscribed polygon sampled in traversal order with every joint included is simple. Locally, project in a direction having positive dot product with the forward tangent, or with both one-sided forward tangents at a joint. The arc and its short chords both advance in that projection. For pairs of parameters separated by a fixed positive distance on the parameter circle, use compactness and injectivity to obtain uniform separation. To compare orientations, fix a point in the bounded region and make the uniform error of the straight interpolation from subarcs to chords smaller than the point's distance from the curve. The interpolation then avoids the point. Use invariance of the position winding number and its values for oriented simple boundaries to show that the polygon has the same orientation.
- The source's short-arc comparison uses absolute curvature less than $\pi$. For the angular-interval argument, show that if all forward tangent directions lie in a real angular interval of width less than $\pi$, the forward chord direction lies in it as well: the chord vector is the integral of the unit tangent weighted by the positive speed. The real tangent-angle increment then splits at the chord direction on that one branch. For the absolute-curvature argument, justify that a common sufficiently fine subdivision makes the absolute curvature on every sampled smooth piece less than $\pi$.
- Verify the vertex lemma's error bound for one sufficiently fine sampling. At each original joint, including the seam, the chord directions approach the respective one-sided tangents, so the combined errors can be made smaller than $\pi-|j|$. At every added smooth vertex, $j=0$; use uniform continuity of the tangent on each smooth piece to control those errors simultaneously.
- Sum the smooth subarc identities and regroup the endpoint corrections with the corner jumps at every vertex, including the seam, to identify the real curved total with the polygon's exterior-angle sum. For an interior-left traversal, establish that the exterior turn at a vertex is $\pi-\beta$ for interior angle $\beta$, including the negative sign at reflex vertices; apply the same angle relation to the one-sided tangents at a corner of the curve. Use triangulation to obtain the interior-angle sum $(m-2)\pi$ for a polygon with $m$ vertices, and hence exterior-angle sum $2\pi$. Show that reversing the traversal negates each smooth contribution and each corner jump, giving $-2\pi$ for an interior-right traversal.

## Sources

- Anton Petrunin and Sergio Zamora Barrera, [*What is differential geometry? Curves and surfaces*, v7, §6C, especially Proposition 6.5, pp. 57–59](https://arxiv.org/pdf/2012.11814v7#page=57), for the cyclic turn and the comparison with an inscribed polygon. Their proof controls the endpoint angles by the [chord lemma, §4B, p. 42](https://arxiv.org/pdf/2012.11814v7#page=42); restricting the tangent directions to a short angular interval gives the real-branch comparison above. [§1D, p. 13](https://arxiv.org/pdf/2012.11814v7#page=13) specifies smooth regular parametrisations, and [§4A, pp. 40–41](https://arxiv.org/pdf/2012.11814v7#page=40) describes their piecewise concatenation. [Theorem A.12, p. 177](https://arxiv.org/pdf/2012.11814v7#page=177) identifies the bounded region; [Theorem A.13, p. 178](https://arxiv.org/pdf/2012.11814v7#page=178) gives the polygon angle sum.
