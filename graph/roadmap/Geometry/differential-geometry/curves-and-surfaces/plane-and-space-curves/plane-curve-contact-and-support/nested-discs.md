# How monotone bending separates circles of contact

Two tangent circles can bound nested discs and still share a point. A plane arc whose positive signed curvature decreases strictly gives a stronger comparison: the growing radius outpaces the displacement of the centre. The resulting gap keeps successive contact points apart even if the curve turns through several revolutions. On a sphere the analogous comparison uses the *pole* and angular radius of each circle. In unrestricted three-space there need not be any surface on which to compare discs, and monotone curvature alone does not prevent a return.

## Expansion

- **Reversed nesting.** For positive strictly increasing signed curvature, containment of the later closed osculating disc in the earlier open disc.
- **The closed annulus.** For positive strictly monotone signed curvature on a compact arc, pairwise disjointness of the osculating circles and coverage of the larger extreme closed disc minus the smaller extreme open disc. Constancy on this annulus of any function differentiable on a neighborhood of it and constant on each circle.
- **Injectivity beyond positive curvature.** Injectivity for strictly monotone signed curvature, including strictly negative curvature and a zero at an endpoint or in the interior. At a zero, strict containment of the finite osculating discs on each nonzero side in the corresponding open half-plane bounded by the limiting tangent line, with opposite half-planes at an interior sign change.
- **Multiple contacts.** For positive strictly monotone signed curvature, exclusion of a line tangent at two distinct parameters and of a circle tangent at three distinct parameters. With a change of sign, the possibility of a double tangent line on an injective arc.
- **Spherical data.** On a round sphere scaled to unit radius, with position $x$ and arclength $s$, let $T=x'$, $e=x\times T$ and $T'=-x+ge$ for signed geodesic curvature $g$. Targets: ordinary curvature $q=\sqrt{1+g^2}$ and the osculating plane section $\langle y,P\rangle=\cos r$ for $\|y\|=1$, with pole $P=(gx+e)/q$ and angular radius $r=\operatorname{arccot}g\in(0,\pi)$.
- **Pole motion.** With $N=T'/q$, $B=T\times N$ and $B'=-\tau N$, the identities $P=B$ and $\tau=g'/(1+g^2)=-r'$. For nowhere-zero torsion, strict monotonicity of $r$, pole speed $|r'|$, and exclusion of great-circle segments on every subinterval of positive length.
- **Spherical separation.** Injectivity of a spherical arc with nowhere-zero space torsion. For two distinct parameters, strict inequality between spherical pole distance and the absolute difference of angular radii, and containment of the smaller closed cap in the larger open cap. For stereographic projection from a point off the intervening compact subarc and both osculating circles: preservation of generalized circles, contact order and the sign of signed geodesic curvature variation, strict monotonicity of planar signed curvature for $g'\ne0$, and disjointness of the osculating circles even across an inflection.
- **Interpolation in unrestricted space.** The Ghomi–Raffaelli interpolation target in dimension at least three for a positive-curvature $C^m$ immersion, $m\ge2$, with prescribed $C^{m-2}$ curvature strictly above the seed curvature everywhere. Preservation of positions and tangents at finitely many specified parameters, smoothness for smooth data and retention of unit speed.
- **Spatial return.** Existence of a smooth space curve with strictly decreasing positive curvature that passes twice through one point with nonparallel tangents and whose intervening subarc lies on no sphere.

## Depends on

- [Offsets and the path of curvature centres](offsets-and-centres.md)
- [Curvature of a space curve](../f-ry-milnor-theorem/curvature.md)
- [Signed bending at arbitrary speed](../hopf-s-umlaufsatz/bending-at-arbitrary-speed.md)
- [Centre and signed radius](../../../../euclidean-geometry/spheres/spheres-with-a-centre-and-radius/centre-and-signed-radius.md)

## Proof depends on

- [Length of the curvature-center path](curvature-center-path-length.md)
- [Strict nesting of osculating discs](strictly-nested-osculating-discs.md)
- [Positive strictly monotone curvature implies injectivity](positive-monotone-curvature-injectivity.md)
- [Three distinct points of a cospherical set are affinely independent](../../../../euclidean-geometry/spheres/spheres-with-a-centre-and-radius/three-distinct-points-of-a-cospherical-set.md)

## Sources

- A. Petrunin and S. Zamora Barrera, [*What is differential geometry?: curves and surfaces*, v7](https://arxiv.org/pdf/2012.11814v7#page=61), §6E, Lemma 6.11, Theorem 6.13, Exs. 6.14–6.16 and the annulus discussion, pp. 61–63; semisolutions p. 192. For 6.16 the hint compares osculating circles on the sphere. The conclusion of 6.14 is obtained here by positional interpolation, not by assuming a change of torsion produces an intersection.
- M. Ghomi, [*Vertices of closed curves in Riemannian surfaces*, v1](https://arxiv.org/pdf/1006.4182v1), §2, Lemma 2.2 and the paragraph following, p. 3 (stereographic projection and signed curvature variation); A. Kurnosenko, [*Around Vogt’s theorem*, v2](https://arxiv.org/pdf/math/0601440v2), §4, eq. (8), Theorem 4.2 and Corollary 4.3, pp. 5–7 (disjointness for strictly monotone planar curvature). The spherical conclusion is an application of these results.
- M. Ghomi and M. Raffaelli, [*h-Principles for smooth curves and knots with prescribed curvature*](https://people.math.gatech.edu/~ghomi/Papers/cpc.pdf), revision of 18 May 2026, Theorem 1.1, p. 1, and §3, Proposition 3.1 and its application to the subdivision, p. 3. The spatial return is an application, not an example quoted from the paper.
