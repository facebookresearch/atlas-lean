# Failed Fano classification from the ordinary-line partition

Let $A$ and $B$ be disjoint, finite, nonempty subsets of the real affine
plane, with $|A|\ge 3$, and put $P=A\cup B$. Suppose that the lines containing
exactly two points of $P$ are precisely the lines determined by two distinct
points of $A$. Let $w:P\to\mathbb R$ be positive at each point, with
$\sum_{p\in P\cap\ell} w(p)=1$ for every affine line $\ell$ determined by two
distinct points of $P$.

Then $P$ is a failed Fano configuration, and $A=\{p\in P:w(p)=1/2\}$.

## Depends on

- [Ordinary lines of a finite planar point set](../../../../part-04/growth-of-the-number-of-ordinary-lines/ordinary-lines.md)
- [Magic configurations of weighted planar points](../magic-configurations-of-weighted-planar-points.md)
- [Failed Fano configuration](../failed-fano-configuration.md)

## Proof depends on

- [Projective completion of an affine plane](../../../../../affine-and-projective-geometry/projective-spaces-and-incidence/projective-completion-of-an-affine-plane.md)
- [Projectivity and projective linear group](../../../../../affine-and-projective-geometry/projective-transformations-and-cross-ratio/projectivity-and-projective-linear-group.md)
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

1. Place the affine plane at $z=1$, tangent to the unit sphere $S$ centered at
   the origin. For $p=(x,y)$ let $v_p=(x,y,1)$. The great circle $D(p)$ is cut out by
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
4. By Theorem 3 and the definition of the sphere-dual, there is a failed
   Fano configuration $F$ in the plane $\Pi'$ tangent to $S$ at $s\in S$
   such that $\{D(p):p\in P\}=\{D_{\Pi'}(f):f\in F\}$. Here $D_{\Pi'}$ is
   the same point–line duality using $\Pi'$. The circles $D(p)$ and
   $D_{\Pi'}(f)$ coincide exactly when their normal vectors $v_p$ and $f$
   are proportional. Because $\Pi'$ has equation $s^{\mathsf T}f=1$, the
   equality of the circle sets gives $s^{\mathsf T}v_p\ne 0$ for every
   $p\in P$ and gives $F$ exactly as the central projection of $P$:
   $f=v_p/(s^{\mathsf T}v_p)$, with each $f\in F$ obtained this way.

    Choose orthonormal vectors $e_1,e_2$ perpendicular to $s$ and use
    $f=s+a e_1+b e_2$ as affine coordinates $(a,b)$ on $\Pi'$. Set
    $M=(e_1\;e_2\;s)$. Writing $[v]$ for the projective point represented
    by a nonzero vector $v$, the projection in these coordinates is
    $[v_p]\mapsto[M^{\mathsf T}v_p]$: the last coordinate is
    $s^{\mathsf T}v_p$, so normalizing it to $1$ gives $[a:b:1]$.
    The matrix $M^{\mathsf T}$ is invertible, so this map is a projectivity.
    Composing it with the projectivity from $F$ to the representative in
    the failed Fano definition shows that $P$ is itself a failed Fano
    configuration. The seven points of $P$, their images in $F$, and the
    representative are all finite in their respective affine charts.

## Sources

- E. Ackerman, K. Buchin, C. Knauer, R. Pinchasi, and G. Rote, [*There Are Not Too Many Magic Configurations*](https://doi.org/10.1007/s00454-007-9023-0), Discrete Comput. Geom. 39 (2008), 3–16, publisher's edition: §1, magic weighting and failed Fano equivalence (p. 3), Fig. 1 (p. 4), the paragraph defining the partition (pp. 4–5), Theorem 2 and Fig. 2(a)–(b) (p. 5), and the duality paragraph, Theorem 3 and Fig. 3 (p. 6).
