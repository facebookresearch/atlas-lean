# Four blue great circles force the failed Fano dual

Let $A$ and $B$ be disjoint finite sets of red and blue great circles, respectively, on a unit sphere, with $|A|\ge 3$ and $|B|=4$. Assume that the ordinary vertices of $A\cup B$, the points on exactly two of its circles, are precisely the intersections of pairs of distinct red circles. Suppose each circle has positive weight and the weights of the circles through each vertex of $A\cup B$ sum to $1$. Then $A\cup B$ is the sphere-dual of a failed Fano configuration.

## Depends on

- [Spherical great-circle arrangements](great-circle-arrangements.md)
- [Sphere-dual of a failed Fano configuration](sphere-dual-failed-fano-configuration.md)

## Proof depends on

- [No three of four blue great circles are concurrent](four-blue-circles-no-three-concurrent.md)
- [Existence and uniqueness of a projectivity on projective frames](../../../../../affine-and-projective-geometry/projective-transformations-and-cross-ratio/fundamental-theorem-of-projective-frames.md)
- [Quadrangle criterion for the dual of the failed Fano configuration](failed-fano-quadrangle-criterion.md)

## Informally uses

- [Intersections on blue circles are vertices of the blue arrangement](blue-circles-cross-only-at-blue-vertices.md), also used in the authors' version's final identification.
- [Planar incidence and its sphere-dual](planar-incidence-and-its-sphere-dual.md), for the interpretation of that identification on the point side.

## Expansion

The journal proof of Corollary 5 rules out three concurrent blue circles and then invokes Claim 4. The last paragraph of Lemma 1 in the authors' version instead takes the case of three red circles and four blue circles with no triple concurrence. It asserts one combinatorial type of blue arrangement, as in Fig. 3, and identifies the unique red completion by inspection. In that completion, red–blue crossings occur only at blue vertices and at most one red circle passes through each blue vertex.

Derived here, not stated by the cited sources: The four projective normal directions form a projective frame, since concurrency of three circles means their three normals are linearly dependent. A linear map on normals taking this frame to the normals of $x=0$, $y=0$, $z=0$ and $x+y+z=0$ induces an isomorphism of spherical subdivisions by its inverse transpose followed by radial normalization. In this model, central projection to the slice $x+y=1$ takes the face $x,y>0$, $0<-z<x+y$ to the open unit square in coordinates $(x,-z)$. Across its two opposite edges $z=0$ and $z=-x-y$ the neighbours are triangles: $x,y,z>0$ on the first side and $x,y>0$, $-z>x+y$ on the second. This supplies the face needed by Claim 4 without treating Fig. 3 as a separate theorem.

Derived here, not stated by the cited sources: For the authors' inspection step, each red circle meets each blue circle in one antipodal pair, and each pair it meets belongs to exactly two blue circles. Thus the red circle pairs up the four blue labels into two disjoint pairs of labels. The two corresponding blue vertex pairs span its unique plane through the sphere's centre. Conversely, each of the three partitions into pairs gives such a red circle: its plane is different from each blue plane because it contains the vertex pair belonging to the other two blue circles. The three red circles so constructed use disjoint sets of blue vertices. In the weighted setting each blue circle has just three blue vertex pairs, so $|A|\ge 3$ and distinct red crossings on a fixed blue circle force $|A|=3$. Under point–line duality the four blue circles correspond to a complete quadrangle, and the three red circles correspond to the intersections of its opposite sides, as in the definition of the failed Fano configuration.

## Sources

- E. Ackerman, K. Buchin, C. Knauer, R. Pinchasi, and G. Rote, [*There Are Not Too Many Magic Configurations*](https://doi.org/10.1007/s00454-007-9023-0), Discrete Comput. Geom. 39 (2008), 3–16, §1 and Figs. 1–3 (pp. 3–6), Theorem 3 (p. 6) for the standing hypotheses, and §2, Claim 4 and Corollary 5 (pp. 8–9) for the four-blue-circle case.
- The same authors, [authors' version dated 27 February 2007](https://page.mi.fu-berlin.de/rote/Papers/pdf/There+are+not+too+many+magic+configurations.pdf), Fig. 3 (p. 3) and the proof of Lemma 1 (pp. 4–5, especially its last paragraph on p. 5). This is the inspection argument, not the numbering or proof of the journal corollary.
