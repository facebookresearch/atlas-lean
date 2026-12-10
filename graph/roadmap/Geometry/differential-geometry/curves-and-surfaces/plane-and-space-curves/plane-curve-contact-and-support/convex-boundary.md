# Tangent directions on a convex boundary

The same supporting line can touch a convex body along an entire segment. As the point of contact travels around a smooth boundary, these segments account for pauses in the turning of the tangent, not for reversals. Conversely, for a simple closed plane curve, the sign of its bending tests whether the region it encloses is convex. All curves below are regular.

## Expansion

- For a smooth boundary of a closed planar convex region with interior, the tangent line at any boundary point is its unique supporting line there: the region is in one of the two closed half-planes it bounds. This is uniqueness of a line at a point, not of a point on a line.
- On a compact convex boundary traversed positively **once** by a smooth embedding of the circle, the points with a prescribed oriented unit tangent $u$ form the face minimising height in the left normal direction to $u$. Its preimage is a single parameter or a closed interval in the parameter circle.
- For that traversal a lifted tangent angle is nondecreasing and gains exactly $2\pi$ over one lap, so the unsigned turning is $2\pi$. A flat face gives a constant interval of the lift. Travelling several times around the same image does not have this once-around conclusion.
- If a proper smooth embedded copy of the real line is the whole boundary of an unbounded closed convex region with interior, orient it with the region to its left. A ray contained in the region restricts all tangent directions to one closed semicircle; they traverse an interval of it monotonically, and the total unsigned turn is at most $\pi$.
- Let a smooth simple arc run from $p$ to $q$ with $p\ne q$, with every other point strictly to the right of the directed line $pq$. Its signed curvature is positive somewhere; a left-side arc has negative curvature somewhere. The strict assertion fails without simplicity, and comparison just with a parallel supporting line gives only a weak sign.
- A smooth Jordan boundary encloses a convex region exactly when its signed curvature has one weak sign throughout. With the region on the left the sign is nonnegative; strict positivity is not necessary.
- If a nonstraight smooth simple arc has nonnegative signed curvature and its endpoints realise the diameter of its image, adding their chord gives the boundary of a convex region. For a straight segment the enclosed region degenerates to the segment.
- A compact smooth simple plane arc with $|k|\ge1$ has diameter at most two. Self-intersecting arcs with this lower curvature bound can have arbitrarily large diameter. A smooth simple closed plane curve of diameter greater than two must attain $|k|<1$.
- For a **closed convex** regular $C^2$ boundary of a compact planar convex region, curvature at least one gives an enclosing unit disc. The Euclidean Blaschke comparison places the entire region in the unit disc tangent at any chosen boundary point, on the inward-normal side. This uses a closed convex boundary, not just an arc with the same pointwise bound.

## Depends on

- [One-sided curvature comparison](side-of-contact.md)
- [Convex bodies in Euclidean space](../../../../convex-geometry/convex-bodies/hyperplane-sections/hyperplane-slicing-problem/is-convex-body.md)
- [Tangent angles in arclength](../hopf-s-umlaufsatz/is-tangent-angle-lift.md)

## Sources

- A. Petrunin and S. Zamora Barrera, [*What is differential geometry?: curves and surfaces*, v7](https://arxiv.org/pdf/2012.11814v7), §3F, Ex. 3.16, Proposition 3.17 and Corollary 3.18, pp. 33–35, hint p. 189 (supporting tangents in the proof of 3.17); §7B, Observation 7.1, p. 65; §7D, Proposition 7.9, Lemma 7.10 and Exs. 7.11–7.13, pp. 67–69, hints pp. 192–193.
- A. Borisenko and V. Miquel, [*A discrete Blaschke Theorem for convex polygons in 2-dimensional space forms*, v1](https://arxiv.org/pdf/2305.07566v1), §1, pp. 1–2: the smooth Euclidean comparison recalled before Theorem 1 and its circumradius statement for a closed convex $C^2$ curve. The discrete polygonal estimate has a different constant.
