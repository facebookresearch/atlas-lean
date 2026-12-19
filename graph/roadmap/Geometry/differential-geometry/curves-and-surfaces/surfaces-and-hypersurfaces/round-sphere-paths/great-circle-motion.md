# Following a great circle past its shortest arc

On the unit sphere in Euclidean three-space, free motion at constant speed is determined by a point and a tangent vector. Its equation keeps making sense after its path ceases to be a shortest route. The distinction is visible already on the equator: the longer way round has normal acceleration just as the shorter way does.

## Expansion

- A smooth path $x$ on the round unit sphere is an affinely parametrised geodesic exactly when its ambient acceleration is normal to the sphere. In that case its speed $a$ is constant and differentiating $x\cdot x=1$ gives $x''=-a^2x$.
- Given $x(0)=p$ and $x'(0)=v\perp p$, the solution on all of $\mathbb R$ is $x(t)=p\cos(at)+(v/a)\sin(at)$ for $a=\|v\|>0$, and $x(t)=p$ for $v=0$. Thus a nonstationary geodesic moves in the plane spanned by $p$ and $v$, with angle affine in time.
- For a unit-speed great circle, its velocity and a fixed unit normal to its plane form a parallel tangent frame: their ordinary derivatives have zero tangent projection. Parallel transport along this path keeps the two coefficients in that frame constant.
- For $p,q\in S^2$, every continuous rectifiable spherical path between them has length at least $\alpha=\arccos(p\cdot q)$, and some great-circle arc attains this bound (the constant path when $p=q$). Thus the infimum is $\alpha$ even if the competitors are restricted to piecewise $C^1$ paths; the straight chord in space instead has length $2\sin(\alpha/2)$. For $0<\alpha<\pi$ there is exactly one unit-speed piecewise $C^1$ minimiser starting at $p$ and ending at $q$ on $[0,\alpha]$: the shorter arc in their span.
- From $p$ to $-p$, each initial unit tangent gives a different minimising semicircle. Along each unit-speed geodesic from $p$, the segment starting there minimises up to and including length $\pi$, but no longer; the cut locus of $p$ is the singleton $\{-p\}$.

## Depends on

- [Geodesic velocity curves](../../../differentiable-manifolds/riemannian-geometry/geodesic-flow/is-geodesic-velocity-curve.md)
- [Has Covariant Deriv Along](../../../differentiable-manifolds/riemannian-geometry/covariant-derivatives-along-curves-jacobi-fields/has-covariant-deriv-along.md)
- [Length of a $C^1$ curve](../../../../../Analysis/real-functions/multivariable-calculus/integration-in-several-variables/length-of-a-curve/curve-length-eq-integral-norm-deriv.md)

## Sources

- Frédéric Paulin, [*Introduction topologique à la géométrie*](https://www.imo.universite-paris-saclay.fr/~frederic.paulin/notescours/cours_GeometrieM1Orsay.pdf), 2025–26, §8.6, Proposition 8.20 and its calculation, p. 351; Fig. 18, p. 352.
- Joel W. Robbin and Dietmar A. Salamon, [*Introduction to Differential Geometry*](https://web.archive.org/web/20120526142843id_/http://www.math.ethz.ch:80/~salamon/PREPRINTS/diffgeo.pdf), 12 January 2011, §2.1 Example 2.5, pp. 83–84; §2.3 Example 2.23, p. 97; §3.3.3 Exercise 3.34, p. 158. In the authors’ revised text (27 October 2024), the distance formula is §4.2, Example 4.2.5, p. 185, equation (4.2.3); it also has this locator in the [23 August 2021 text](https://arquivo.pt/wayback/20210921232959mp_/https://people.math.ethz.ch/~salamon/PREPRINTS/diffgeo.pdf).
- Jean Gallier and Jocelyn Quaintance, [*Differential Geometry and Lie Groups: A Computational Perspective*, vol. I](https://www.engineering.upenn.edu/~jean/diffgeom-spr-I.pdf), 9 October 2025, §15.4 Problem 15.11(1–2), p. 440; §16.1, p. 444; §16.2, Fig. 16.5 and the text following Definition 16.12, p. 456; §16.3, round-sphere cut locus, p. 464.
- Anton Petrunin and Sergio Zamora Barrera, [*What is differential geometry?: curves and surfaces*, v7](https://arxiv.org/pdf/2012.11814v7), §2H, Observation 2.22 and its polygonal comparison, pp. 24–25.
