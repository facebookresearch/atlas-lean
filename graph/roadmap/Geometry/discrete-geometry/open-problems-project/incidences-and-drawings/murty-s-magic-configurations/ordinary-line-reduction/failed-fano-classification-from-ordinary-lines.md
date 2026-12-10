# Failed Fano classification from the ordinary-line partition

Let $A$ and $B$ be disjoint, finite, nonempty subsets of the real affine
plane, with $|A|\ge 3$, and put $P=A\cup B$. Suppose that the lines containing
exactly two points of $P$ are precisely the lines determined by two distinct
points of $A$. Let $w:P\to\mathbb R$ be positive at each point, with
$\sum_{p\in P\cap\ell} w(p)=1$ for every affine line $\ell$ determined by two
distinct points of $P$.

Then $P$ is a failed Fano configuration: in the chart $[x:y:1]$ of
$\mathbb{RP}^2$ it is the image of the seven-point configuration of Fig. 1
under a real projectivity. Moreover, $A=\{p\in P:w(p)=1/2\}$.

## Depends on

- [Ordinary lines of a finite planar point set](../../../../part-04/growth-of-the-number-of-ordinary-lines/ordinary-lines.md)
- [Magic configurations of weighted planar points](../magic-configurations-of-weighted-planar-points.md)
- [Failed Fano configuration](../failed-fano-configuration.md)
- [Projectivity and projective linear group](../../../../../affine-and-projective-geometry/projective-transformations-and-cross-ratio/projectivity-and-projective-linear-group.md)

## Proof depends on

- [Point–line duality on the sphere](../weighted-great-circle-arrangements/point-line-duality-on-the-sphere.md)
- [Planar incidence and its sphere-dual](../weighted-great-circle-arrangements/planar-incidence-and-its-sphere-dual.md)
- [Spherical great-circle arrangements](../weighted-great-circle-arrangements/great-circle-arrangements.md)
- [Sphere-dual of a failed Fano configuration](../weighted-great-circle-arrangements/sphere-dual-failed-fano-configuration.md)
- [Classification of weighted red and blue great circles](../weighted-great-circle-arrangements/classification-of-weighted-great-circle-arrangements.md)

## Expansion

The paragraph before Theorem 3 passes from the plane to the sphere by the
point–line duality of Fig. 2 and states the forward incidence implication.

Derived here, not stated by the cited sources: the following details make the
transfer between Theorems 2 and 3 explicit.

1. Place the affine plane at $z=1$ for the unit sphere centered at the origin.
   For $p=(x,y)$ let $v_p=(x,y,1)$. The great circle $D(p)$ is cut out by
   $u^{\mathsf T}v_p=0$. Distinct points give distinct great circles: two
   proportional normals with last coordinate $1$ must be equal. For an affine
   line $\ell$, the pair $D(\ell)$ is $\{u,-u\}$, where $u=(u_1,u_2,u_3)$ is a
   unit normal to the plane through the origin and $\ell$. Since that plane
   cuts $z=1$ precisely in $\ell$, one has incidence in both directions:
   $p\in\ell$ if and only if $u\in D(p)$, equivalently $-u\in D(p)$.
2. A line determined by distinct $p,q\in P$ gives the intersection pair of
   $D(p)$ and $D(q)$: both contain $D(\ell)$, and two distinct great circles
   meet in just one antipodal pair. Conversely, if $u$ is on two circles
   $D(p),D(q)$, the equation $u_1x+u_2y+u_3=0$ defines an affine line through
   $p,q$. Indeed, $u_1,u_2$ cannot both vanish since then $u^{\mathsf T}v_p$
   could not be zero. Thus every arrangement vertex comes from a determined
   affine line, and the points on that line index exactly the circles through
   either vertex in the pair.
3. Use the images of $A$ and $B$ as the two circle classes, with
   $W(D(p))=w(p)$. They are disjoint and nonempty, and the first has at least
   three circles by injectivity. A vertex is ordinary if and only if its
   affine line contains exactly two points of $P$. These lines are exactly
   those determined by pairs in $A$, so the ordinary vertices are exactly
   the intersections of pairs of circles from the image of $A$. The incidence
   correspondence also gives the same sum of positive weights, namely $1$,
   at each vertex as on its affine line. Theorem 3 therefore applies, and its
   half-weight conclusion pulls back to $A$ without any change of scale.
4. Identify antipodal sphere points, so each great circle is the projective
   line $L_v=\{[u]:u^{\mathsf T}v=0\}$ for its normal $v$. By Theorem 3 the
   resulting line arrangement is the dual of a failed Fano configuration
   $F$, up to projectivity. Let $T$ be an invertible matrix giving this
   projectivity from the dual of $P$ to the dual of $F$ (the identity if they
   coincide). It takes $L_v$ to $L_{T^{-\mathsf T}v}$ because
   $(Tu)^{\mathsf T}(T^{-\mathsf T}v)=u^{\mathsf T}v$. Thus the inverse
   transpose takes $P$ to $F$. The failed Fano definition makes $F$
   projectively equivalent to Fig. 1, so composing gives a projectivity from
   $P$ to Fig. 1. Both these point sets lie in the original affine chart,
   so the inverse gives the claimed bijection from Fig. 1 to $P$; the
   projectivity need not preserve the whole chart.

## Sources

- E. Ackerman, K. Buchin, C. Knauer, R. Pinchasi, and G. Rote, [*There Are Not Too Many Magic Configurations*](https://doi.org/10.1007/s00454-007-9023-0), Discrete Comput. Geom. 39 (2008), 3–16, publisher's edition: §1, magic weighting and failed Fano equivalence (p. 3), Fig. 1 (p. 4), the paragraph defining the partition, Theorem 2 and Fig. 2(a)–(b) (p. 5), and the duality paragraph, Theorem 3 and Fig. 3 (p. 6).
