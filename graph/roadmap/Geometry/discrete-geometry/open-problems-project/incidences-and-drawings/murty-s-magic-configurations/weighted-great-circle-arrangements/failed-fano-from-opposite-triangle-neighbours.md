# Failed Fano duality from a blue quadrangle with opposite triangular neighbours

Let $A$ and $B$ be finite disjoint nonempty sets of red and blue great circles, respectively, on a unit sphere, with $|A|\ge 3$. Assume that the ordinary vertices of $A\cup B$ (points on exactly two of its circles) are exactly the pairwise red intersections, and that the circles have positive weights summing to $1$ at each vertex of $A\cup B$. Consider a quadrangle face of the arrangement of $B$ such that exactly two blue circles pass through each of its four vertices and it has triangle faces adjacent across two opposite edges. Then $A\cup B$ is the sphere-dual of a failed Fano configuration.

## Depends on

- [Spherical great-circle arrangements](great-circle-arrangements.md)
- [Sphere-dual of a failed Fano configuration](sphere-dual-failed-fano-configuration.md)

## Proof depends on

- [Intersections on blue circles are vertices of the blue arrangement](blue-circles-cross-only-at-blue-vertices.md)
- [The opposite triangular neighbours of a blue quadrangle have antipodal tips](blue-quadrangle-antipodal-triangle-tips.md)
- [Excluding extra circles at a blue quadrangle with two red diagonals](blue-quadrangle-circle-exhaustion.md)
- [Point–line duality on the sphere](point-line-duality-on-the-sphere.md)
- [Failed Fano configuration](../failed-fano-configuration.md)
- [Projective frame and general position](../../../../../affine-and-projective-geometry/projective-transformations-and-cross-ratio/projective-frame-and-general-position.md)
- [Existence and uniqueness of a projectivity on projective frames](../../../../../affine-and-projective-geometry/projective-transformations-and-cross-ratio/fundamental-theorem-of-projective-frames.md)

## Expansion

Use the labels of Claim 4 and Fig. 4. The paper notes that a red circle $r_1$ must pass through $x_1$ and cannot cross $t_1$, so it crosses $d$; it then says that $r_1$ must pass through $x_3$ and gives $r_2$ through $x_2,x_4$ by symmetry. Spell out these red-diagonal steps before invoking the exhaustion result. After excluding extra circles, the paper identifies the configuration by inspection of Figs. 3–4: it notes that the only intersection absent from Fig. 4, modulo antipodes, is the common intersection of $s_1,s_3,r_3$. Spell out why this incidence pattern gives the projective equivalence to Fig. 1 rather than just the same combinatorial type.

Derived here, not stated by the cited sources: For the red diagonals, use the two sectors of $d$ and $t_1$ at $x_1$ and the fact that red circles cannot cross open blue edges. An exit from $t_1$ at either other vertex would force $r_1$ to equal a blue side through $x_1$; an exit from $d$ at $x_2$ or $x_4$ would do the same. Once the circles are exhausted, show that $r_3$ must meet $s_1$ at its intersection with $s_3$: the other blue vertices on $s_1$ already carry red circles.

Derived here, not stated by the cited sources: In the projective plane of normals to the circle planes, the four blue circles give a projective frame, since any three blue circles include a pair of consecutive side circles whose intersection at a corner has no third blue circle. Each red circle gives the intersection of two opposite sides of the complete quadrangle on that frame: passing through a blue crossing means its normal lies on the line joining the two corresponding blue normals. Send the frame to the four corners of Fig. 1 by a projectivity; the three intersections of opposite sides then go to the three diagonal points of Fig. 1. Choose a tangent affine plane whose line at infinity avoids the seven projective points of the dual configuration so that these points represent an affine failed Fano configuration under the stated sphere duality.

## Sources

- E. Ackerman, K. Buchin, C. Knauer, R. Pinchasi, and G. Rote, [*There Are Not Too Many Magic Configurations*](https://doi.org/10.1007/s00454-007-9023-0), Discrete Comput. Geom. 39 (2008), 3–16, §1 and Fig. 1 (pp. 3–4), Theorem 3 and Fig. 3 (p. 6), and Claim 4 and Fig. 4 (p. 8).
