# How monotone bending separates circles of contact

Two tangent circles can bound nested discs and still share a point. A plane arc whose positive signed curvature decreases strictly gives a stronger comparison: the growing radius outpaces the displacement of the centre. The resulting gap keeps successive contact points apart even if the curve turns through several revolutions. On a sphere the analogous comparison uses the *pole* and angular radius of each circle. In unrestricted three-space there need not be any surface on which to compare discs, and monotone curvature alone does not prevent a return.

## Expansion

- For positive strictly increasing signed curvature, the order of strict disc containment reverses: the later closed disc lies in the earlier open disc.
- On a compact arc of positive strictly monotone signed curvature, the osculating circles are pairwise disjoint and fill the larger extreme closed disc minus the smaller extreme open disc. A function differentiable on a neighborhood of this closed annulus and constant on each circle is constant on the annulus: its restriction to the original arc has zero derivative because the arc shares the circle's tangent at every parameter.
- Extend injectivity to strictly monotone signed curvature that is not everywhere positive. Reflection reduces the strictly negative case to the positive case. At a zero, account for the tangent line itself and for a zero at an endpoint: on each side where the curvature is nonzero, nesting and the limiting tangent half-plane put every finite osculating disc strictly on its own side of the line. At an interior sign change the two families lie on opposite sides.
- For positive strictly monotone signed curvature, a line cannot be tangent at two distinct parameters: it would have to touch both boundaries of strictly nested discs without crossing either. A circle cannot be tangent at three distinct parameters: its first and third contacts put points strictly inside and strictly outside the middle disc, forcing it to cross the middle boundary rather than be tangent to it. A change of sign permits a line tangent at two parameters even though the arc remains injective.
- **On a round sphere.** Rescale to the unit sphere and use arclength $s$. For position $x$, put $T=x'$, $e=x\times T$, and define signed geodesic curvature $g$ by $T'=-x+ge$. The ordinary curvature is $q=\sqrt{1+g^2}$. The osculating plane cuts out the spherical circle $\langle y,P\rangle=\cos r$ on the unit sphere, with pole $P=(gx+e)/q$ and angular radius $r=\operatorname{arccot}g\in(0,\pi)$.
- With $N=T'/q$, $B=T\times N$, and torsion defined by $B'=-\tau N$, identify $P=B$ and obtain $\tau=g'/(1+g^2)=-r'$. If $\tau$ never vanishes, $r$ is strictly monotone and $P$ has speed $|r'|$. The derivative of its unit tangent $\operatorname{sign}(g')(x-ge)/q$ has a nonzero component along $T$, ruling out a great-circle segment on every subinterval of positive length, since great-circle acceleration in arclength is radial.
- Nowhere-zero space torsion on a spherical arc excludes a repeated position. For any two parameters, stereographically project from a point off the intervening compact subarc and off both osculating circles. The projection preserves the sign of signed geodesic curvature variation, so $g'\ne0$ gives strictly monotone planar signed curvature. The planar spiral comparison must give disjointness even across an inflection; preservation of generalized circles and contact order then transfers the disjointness back to the sphere. In the pole argument, the absence of a minimizing great-circle segment gives spherical endpoint distance strictly less than the absolute difference of angular radii, placing the smaller closed cap in the larger open cap.
- **In unrestricted space.** Use Ghomi and Raffaelli's interpolation theorem in dimension at least three to preserve positions and tangents at finitely many prescribed parameters of a positive-curvature seed. For a $C^m$ immersion with $m\ge2$, the prescribed curvature is $C^{m-2}$ and must be strictly above the seed curvature at every parameter. Smooth data allow a smooth interpolant, and unit speed can be retained.
- For the spatial return, use the seed $(\cos t,\sin t,t(t-8\pi))$ on $[-1,8\pi+1]$. Its curvature is positive because the last component of the cross product of velocity and acceleration is one. Reparametrize by increasing arclength $s\in[0,L]$. With $K$ the maximum seed curvature, prescribe $K+1+L-s$ and pin positions and tangents at the parameters corresponding to $t=0,2\pi,4\pi,8\pi$. The first and last pinned positions coincide with nonparallel tangent directions; the first three pinned positions are distinct and collinear, ruling out any sphere containing the subarc between visits. The two visits occur at interior parameters, not at a periodic closure.

## Depends on


- [Offsets and the path of curvature centres](offsets-and-centres.md)
- [Ordinary curvature of a space curve](../f-ry-milnor-theorem/curvature.md)
- [Signed bending at arbitrary speed](../hopf-s-umlaufsatz/bending-at-arbitrary-speed.md)

## Proof depends on

- [Length of the curvature-center path](curvature-center-path-length.md)
- [Strict nesting of osculating discs](strictly-nested-osculating-discs.md)
- [Positive strictly monotone curvature implies injectivity](positive-monotone-curvature-injectivity.md)

## Sources

- A. Petrunin and S. Zamora Barrera, [*What is differential geometry?: curves and surfaces*, v7](https://arxiv.org/pdf/2012.11814v7#page=61), §6E, Lemma 6.11, Theorem 6.13, Exs. 6.14–6.16 and the annulus discussion, pp. 61–63; semisolutions p. 192. For 6.16 the hint compares osculating circles on the sphere. The conclusion of 6.14 is obtained here by positional interpolation, not by assuming a change of torsion produces an intersection.
- M. Ghomi, [*Vertices of closed curves in Riemannian surfaces*, v1](https://arxiv.org/pdf/1006.4182v1), §2, Lemma 2.2 and the paragraph following, p. 3 (stereographic projection and signed curvature variation); A. Kurnosenko, [*Around Vogt’s theorem*, v2](https://arxiv.org/pdf/math/0601440v2), §4, eq. (8), Theorem 4.2 and Corollary 4.3, pp. 5–7 (disjointness for strictly monotone planar curvature). The spherical conclusion is an application of these results.
- M. Ghomi and M. Raffaelli, [*h-Principles for smooth curves and knots with prescribed curvature*](https://people.math.gatech.edu/~ghomi/Papers/cpc.pdf), revision of 18 May 2026, Theorem 1.1, p. 1, and §3, Proposition 3.1 and its application to the subdivision, p. 3. The seed and strictly decreasing profile above are an application, not an example quoted from the paper.
