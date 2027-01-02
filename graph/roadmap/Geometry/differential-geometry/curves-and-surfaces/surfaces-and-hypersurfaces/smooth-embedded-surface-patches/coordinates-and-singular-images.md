# Where surface coordinates break down

Failure of a parametrisation need not mean failure of embeddedness. The coordinate poles of a sphere admit regular graph charts, whereas no change of coordinates turns the vertex of a double cone into a surface point: its punctured neighbourhood has two components. The examples below apply this distinction to graphs, equations and surfaces of revolution.

## Expansion

- Cover the unit sphere by the six signed coordinate hemispheres, each a graph over an open unit disc. Check that each longitude pole lies in the interior of one of these graph patches, and use compactness to rule out a single chart from an open plane set onto the whole sphere.
- For the unit sphere centered at $(0,0,1)$, show that $(u,v)\mapsto 2(u,v,1)/(1+u^2+v^2)$ has image exactly the sphere minus the origin. Verify that the inverse $(x,y,z)\mapsto(x/z,y/z)$ gives the coordinates where the ray from the origin meets $z=1$.
- Show that positive axis scalings $a,b,c$ take the unit sphere to an embedded ellipsoid. Check that the gradient of the ellipsoid's quadratic equation is nonzero on its level and that the resulting implicit graphs describe the same subset as the scaled charts.
- Determine the regularity and connected components of $x^2+y^2-z^2=k$: one regular component for $k>0$ and two for $k<0$. For $k=0$, contrast a small punctured conical neighborhood of the vertex with a punctured disc: the former has two components, while the latter is connected. Compare this singularity with the smooth plane defined by $z^2=0$, whose defining function has zero gradient everywhere on the plane.
- For an embedded regular profile $(r(t),z(t))$ with $r(t)>0$, verify that the rotated meridian velocity and the circular velocity are independent. For a closed simple profile, establish the embedding of the profile circle times the angle circle. Explain why local angular intervals give charts but the full periodic plane does not.
- Start from the [normalized circle-product map](ring-torus-product-map.md). For a circular profile of radius $b$ centered at $(a,0)$ with $0<b<a$, verify that the image is the regular level $(\sqrt{x^2+y^2}-a)^2+z^2=b^2$ off the axis. Establish the smooth identification with the product of two circles and distinguish it from an isometry with their flat product metric.
- The [Roman surface projection](roman-surface-quotient-map.md) gives the factorization through antipodal identification. Show that its image approaches the origin along three independent coordinate-axis directions and use this to rule out an embedded surface there.

## Depends on

- [Recognising a sheet in a subset of space](recognising-a-sheet.md)

## Proof depends on

- [Circle-product map for the normalized ring torus](ring-torus-product-map.md)
- [Roman surface projection on antipodal classes](roman-surface-quotient-map.md)

## Sources

- A. Petrunin and S. Zamora Barrera, *What is differential geometry?: curves and surfaces*, v7, [§§8B, 8E–G, pp. 77–81 and the hints on pp. 193–194](https://arxiv.org/pdf/2012.11814v7#page=77).
- J. W. Robbin and D. A. Salamon, *Introduction to Differential Geometry*, 12 January 2011, [§1.1.4, Examples 1.15–1.16, p. 10](https://web.archive.org/web/20120526142843id_/http://www.math.ethz.ch:80/~salamon/PREPRINTS/diffgeo.pdf#page=18).
- F. Paulin, *Géométrie différentielle élémentaire*, ENS, 2006–2007, [Exercises E.24, E.35 and E.63(2), pp. 40, 42 and 84](https://www.imo.universite-paris-saclay.fr/~frederic.paulin/notescours/coursENS_geodiff.pdf#page=40).
- J. Gallier and J. Quaintance, *Differential Geometry and Lie Groups: A Computational Perspective*, I, 9 October 2025, [§8.1, Example 8.1, p. 225; §14.2, pp. 412–413](https://www.engineering.upenn.edu/~jean/diffgeom-spr-I.pdf#page=225).
