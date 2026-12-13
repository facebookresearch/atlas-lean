# Comparing two branches on one side of a tangent

One-sided contact is an order between pieces of curves, not just an equality of tangent directions. Compare two smooth regular branches at interior parameters. At a common tangent, orient them in the same direction, take that direction as the horizontal axis and the left normal as positive height. This fixes the sign of every comparison below.

A moving line poses the opposite question: can it turn over without making *any* tangent contact? It may cross the trace transversely. Even a tangent at which the trace crosses the line is forbidden, although such a line does not support the trace.

## Expansion

- Local support means that one branch near the contact stays on one closed side of the other branch. Their tangent lines must agree: transverse branches pass from one open side to the other. Their velocity vectors can still point in opposite directions; reversing one traversal coorients them.
- At cooriented contact represent the branches by heights $f,g$ with $f(0)=g(0)=f'(0)=g'(0)=0$. If $f\ge g$ near zero, then $k_f\ge k_g$ at zero: the signed curvatures there are $f''(0)$ and $g''(0)$. With the order of heights reversed the curvature inequality is reversed too.
- Strict inequality $k_f>k_g$ at zero implies $f(x)>g(x)$ on both sides for all sufficiently small nonzero $x$. Equality of the two curvatures gives no such test: against $g=0$, the branches $f=x^4$ and $f=x^3$ respectively stay on one side and cross.
- A strict curvature comparison at one cooriented contact need not extend to global support. For example, the graph $y=x^2(1-x^2)$ lies strictly above its horizontal tangent for small nonzero $x$, yet below it when $|x|>1$. This compares curvatures at the contact only.
- For a separating simple curve, global support at a contact requires the entire other curve to lie in one of its closed sides. Local support only compares the branches near the specified contact.
- Fix an origin and let $J$ rotate vectors to the left by $\pi/2$. An oriented affine line has unique coordinates $(u,h)\in S^1\times\mathbb R$: its forward direction is $u$ and its equation is $\langle x,Ju\rangle=h$. These coordinates give the space of oriented lines the topology of a cylinder. Reversing the *same* line sends $(u,h)$ to $(-u,-h)$, not generally to $(-u,h)$; the two points are not identified.
- Delete from the cylinder the locus of both orientations of every tangent line to the given trace. At a regular point $p$ with unit tangent $T$, its two forbidden points are $(T,\langle p,JT\rangle)$ and $(-T,-\langle p,JT\rangle)$; at a pointed tip with a common limiting tangent line, include that line too. A nontangent starting line can return with reversed orientation without a tangency exactly when its two representatives lie in the same path component of the complement. The intermediate lines may translate as well as rotate; only the initial and final geometric lines must coincide.
- In the first configuration the two low horizontal feet extend in opposite directions. Tracing the curve from the left foot, it rises through a constriction, rounds the top and returns to the right foot. In line space, traversing it in the two senses gives two disjoint simple traces, each omitting a direction; there is no bitangent joining them. As in Paulin’s first diagram, their complement has a component reaching both ends of the cylinder. The horizontal line below the feet can be lowered with either orientation into that component, so it can be reversed.
- In the second drawing the two branches rise from opposite sides to a pointed tip with a common vertical tangent. In the third the curve climbs from a left-hand tail, bends over at the right and ends on another leftward tail. In both, choose the horizontal reference tangent as height zero and measure direction by an angle modulo $2\pi$. The forbidden set contains a path from $(0,0)$ to $(\pi,0)$ and its image under $(\theta,h)\mapsto(\theta+\pi,-h)$. Their concatenation has odd winding and separates the cylinder’s two ends. The two orientations of the horizontal starting line below the trace lower towards opposite ends, so neither drawing permits reversal. It is the tangent locus in each diagram, not the appearance of a peak or hook alone, that gives this obstruction.

## Depends on

- [Path component of a point](../../../../../Topology/general-topology/path-component.md)
- [Velocity in the Euclidean plane](../hopf-s-umlaufsatz/velocity.md)
- [Signed curvature in arclength](../hopf-s-umlaufsatz/signed-curvature.md)

## Proof depends on

- [Strict second-derivative test applied to the height difference](../../../../../Analysis/real-functions/differential-calculus/local-extrema-and-the-second-derivative-test/is-strict-local-min-of-deriv-deriv-pos.md)

## Sources

- F. Paulin, [*Géométrie différentielle élémentaire*, ENS, 2006–07](https://www.imo.universite-paris-saclay.fr/~frederic.paulin/notescours/coursENS_geodiff.pdf#page=84), §3.9, Ex. E.64, p. 84 (three plane traces and the starting lines); solution sketch E.64, p. 88 (components of the cylinder after deleting tangents).
- A. Petrunin and S. Zamora Barrera, [*What is differential geometry?: curves and surfaces*, v7](https://arxiv.org/pdf/2012.11814v7#page=64), §§7A–C, Observation 7.1, Proposition 7.3, pp. 64–66 (strict comparison at one cooriented contact and the definitions of local and global support).
