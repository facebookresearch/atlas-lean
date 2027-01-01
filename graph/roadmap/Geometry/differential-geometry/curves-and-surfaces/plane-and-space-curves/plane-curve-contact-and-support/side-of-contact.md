# Comparing two branches on one side of a tangent

One-sided contact is an order between pieces of curves, not just an equality of tangent directions. Compare two smooth regular branches at interior parameters. At a common tangent, orient them in the same direction, take that direction as the horizontal axis and the left normal as positive height. This fixes the sign of every comparison below.

A moving line poses the opposite question: can it turn over without making *any* tangent contact? It may cross the trace transversely. Even a tangent at which the trace crosses the line is forbidden, although such a line does not support the trace.

## Expansion

- At a common tangent the velocities can point in opposite directions. Reverse one traversal in that case to coorient the branches.
- In coordinates with the common forward tangent horizontal and its left normal pointing upward, represent the branches by $y=f(x)$ and $y=g(x)$, with $f(0)=g(0)=f'(0)=g'(0)=0$. Identify their signed curvatures at contact as $k_f=f''(0)$ and $k_g=g''(0)$. If $f\ge g$ near zero, then $k_f\ge k_g$; reversing the height order reverses the curvature inequality.
- A strict inequality $k_f>k_g$ implies $f(x)>g(x)$ for all sufficiently small nonzero $x$ on both sides of zero. Equal curvature does not decide the side: relative to $g=0$, the graph of $x^4$ stays on one side and the graph of $x^3$ crosses.
- The strict comparison at one contact does not imply global support. The graph of $x^2(1-x^2)$ lies above its horizontal tangent for sufficiently small nonzero $x$, but below it for $|x|>1$. Global support tests the entire curve, not just its branch at contact.
- Delete both orientations of every tangent line from the oriented-line cylinder. At a regular point $p$ with unit tangent $T$, the deleted pair is $(T,\langle p,JT\rangle)$ and $(-T,-\langle p,JT\rangle)$; at a pointed tip with a common limiting tangent line, delete both orientations of that line as well. A nontangent starting line can return with reversed orientation without a tangency exactly when its two representatives lie in the same path component of the complement. The intervening lines may translate as well as rotate, and transverse crossings of the trace are permitted.
- In the first configuration the two low horizontal feet extend in opposite directions. Tracing the curve from the left foot, it rises through a constriction, rounds the top and returns to the right foot. In line space, traversing it in the two senses gives two disjoint simple traces, each omitting a direction; there is no bitangent joining them. As in Paulin’s first diagram, their complement has a component reaching both ends of the cylinder. The horizontal line below the feet can be lowered with either orientation into that component, so it can be reversed.
- In the second drawing the two branches rise from opposite sides to a pointed tip with a common vertical tangent. In the third the curve climbs from a left-hand tail, bends over at the right and ends on another leftward tail. In both, choose the horizontal reference tangent as height zero and measure direction by an angle modulo $2\pi$. The forbidden set contains a path from $(0,0)$ to $(\pi,0)$ and its image under $(\theta,h)\mapsto(\theta+\pi,-h)$. Their concatenation has odd winding and separates the cylinder’s two ends. The two orientations of the horizontal starting line below the trace lower towards opposite ends, so neither drawing permits reversal. It is the tangent locus in each diagram, not the appearance of a peak or hook alone, that gives this obstruction.

## Depends on

- [Path component of a point](../../../../../Topology/general-topology/path-component.md)
- [Velocity in the Euclidean plane](../hopf-s-umlaufsatz/velocity.md)
- [Signed curvature in arclength](../hopf-s-umlaufsatz/signed-curvature.md)
- [Local support of plane branches](local-support-of-plane-branches.md)
- [Global support by a separating plane curve](global-support-by-a-plane-curve.md)
- [Cylinder coordinates for oriented affine lines](oriented-line-cylinder.md)

## Proof depends on

- [Strict second-derivative test applied to the height difference](../../../../../Analysis/real-functions/differential-calculus/local-extrema-and-the-second-derivative-test/is-strict-local-min-of-deriv-deriv-pos.md)
- [Local support forces a common tangent](local-support-forces-tangency.md)

## Sources

- F. Paulin, [*Géométrie différentielle élémentaire*, ENS, 2006–07](https://www.imo.universite-paris-saclay.fr/~frederic.paulin/notescours/coursENS_geodiff.pdf#page=84), §3.9, Ex. E.64, p. 84 (three plane traces and the starting lines); solution sketch E.64, p. 88 (components of the cylinder after deleting tangents).
- A. Petrunin and S. Zamora Barrera, [*What is differential geometry?: curves and surfaces*, v7](https://arxiv.org/pdf/2012.11814v7#page=64), §§7A–C, Observation 7.1, Proposition 7.3, pp. 64–66 (strict comparison at one cooriented contact and the definitions of local and global support).
