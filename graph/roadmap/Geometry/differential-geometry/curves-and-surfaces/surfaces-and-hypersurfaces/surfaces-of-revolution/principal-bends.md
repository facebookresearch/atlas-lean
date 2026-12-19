# Bending along the two coordinate curves

Write $e_r=(\cos\phi,\sin\phi,0)$ and let $e_z$ point up the rotation axis. Rotate a smooth embedded meridian $(r(s),h(s))$ of unit speed, with $r>0$, to get $X=r e_r+h e_z$. Its two coordinate curves meet orthogonally. Their signed bends in the surface normal can be read off the plane profile, even where it is not a graph over height.

## Expansion


- The normal $N=(X_s\times X_\phi)/r$ is $-h'e_r+r'e_z$. Write $k=r'h''-h'r''$ for the signed curvature in the oriented $(r,h)$ plane. The profile acceleration is $k(-h',r')$.
- For $S=-dN$, the scalar second form in the coordinate basis has diagonal entries $k,rh'$ and zero mixed entry. Thus $X_s$ and $X_\phi/r$ are unit principal directions, of values $k_s=k$ and $k_\phi=h'/r$, respectively. At equality these are still eigenvectors, not distinguished principal lines.
- The half-trace is $(k+h'/r)/2$, while $K=k h'/r=-r''/r$. Reversing $N$ negates both principal values but leaves $K$ unchanged. Where $h'\ne0$, choosing the normal for which the parallel value is positive gives the pair $-r''/|h'|,\ |h'|/r$ in meridian, parallel order. Where $h'=0$, $r''=0$ and $K=0$ without any division by $h'$; the meridian bend need not vanish.
- Where $k\ne0$, the meridional focal point is $(r-h'/k)e_r+(h+r'/k)e_z$: it is the rotated centre of curvature of the profile. Where $h'\ne0$, the parallel focal point is $(h+rr'/h')e_z$ on the axis. These are the finite critical offsets of $X+tN$ at the given point; a zero bend supplies none in that direction. When $r'=0$, every such point has height $h$.
- A full band $s_0\le s\le s_1$ swept once has area $2\pi\int_{s_0}^{s_1}r(s)\,ds$. Its integral of $K$ is $2\pi(r'(s_0)-r'(s_1))$, since the area density in $(s,\phi)$ is $r(s)$. In particular the total Gaussian curvature is zero over one full meridian period of an embedded torus of revolution.

As a consequence of the curvature and focal-point formulas, [Tangent-plane side of the focal points on an elliptic parallel](elliptic-parallel-focal-side.md) locates both focal points on the same side of the tangent plane as the nearby surface when $r''<0$.

The general critical-offset criterion for the normal map and the integration of the curvature density over a band remain separate proof steps for the formulas above.

## Depends on

- [Signed curvature](../../plane-and-space-curves/hopf-s-umlaufsatz/signed-curvature.md)
- [Second fundamental form of a level set](../curvature-of-hypersurfaces/curvature-of-regular-level-sets/level-set-second-fundamental-form.md) (with gradient normal $N$ its tangent form uses $+dN$, the opposite sign)
- [Pointwise formula for a metric in coordinates](../../../differentiable-manifolds/riemannian-geometry/spaces-of-riemannian-metrics/metric-in-coordinates-apply.md)

## Sources

- Frédéric Paulin, [*Introduction topologique à la géométrie*](https://www.imo.universite-paris-saclay.fr/~frederic.paulin/notescours/cours_GeometrieM1Orsay.pdf), M1, 2025–26, §§8.4.1–2, pp. 328–333, especially (53) and (59)–(61) (area, bends and focal points). Integrating the profile formula gives the band curvature identity.
- Anton Petrunin and Sergio Zamora Barrera, [*What is differential geometry?: curves and surfaces*](https://arxiv.org/pdf/2012.11814v7), v7, §11B, Exercise 11.7(a,b), p. 100 (horizontal axis, nonvanishing axial derivative, positive parallel bend).
- Lorenzo Sadun, [*Notes on Differential Forms*](https://arxiv.org/pdf/1604.07862v1), ch. 6 §4, pp. 56–57 (the alternative $+dN$ convention, not a rotational formula).
