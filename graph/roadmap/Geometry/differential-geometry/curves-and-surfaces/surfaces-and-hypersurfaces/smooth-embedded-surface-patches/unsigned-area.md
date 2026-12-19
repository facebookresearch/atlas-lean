# Unsigned area on one patch and across charts

Unsigned area is the Borel measure that on an injective smooth surface chart $X$ assigns a set $B$ in its image the integral of $\|X_u\times X_v\|$ over $X^{-1}(B)$. It measures the image once, without choosing a side. Chart independence uses the absolute Jacobian; the stronger characterisation by curve lengths also compares maps that need not be smooth.

## Proof depends on

- [Hypersurface volume from the unit normal](hypersurface-volume-from-unit-normal.md)

## Expansion

- The area of the parallelogram of chart velocities is $J_X=\|X_u\times X_v\|=\sqrt{EG-F^2}$. For $X(u,v)=(u,v,h(u,v))$ this reduces to $\sqrt{1+\|\nabla h\|^2}$.
- If $H$ is a smooth map from one sheet to another, its area scale at a point is the absolute determinant of its differential in orthonormal tangent bases. It is independent of those bases and multiplies under composition. In particular $J_{X\circ\phi}=(J_X\circ\phi)|\det D\phi|$ for a change of plane coordinates.
- For a Borel set $B$ inside an injective chart, integrate a nonnegative Borel scalar $f$ by integrating $(f\circ X)J_X$ on $X^{-1}(B)$; use positive and negative parts for integrable signed $f$. On multiple charts a countable disjoint Borel subdivision gives the same integral for every such subdivision. Taking $f=1$ gives a measure finite on compact subsets.
- For a diffeomorphism of smooth surfaces the integral over an image set equals the source integral weighted by the absolute tangential Jacobian. Without injectivity that expression can count repeated sheets: the angular parametrisation of a circular cylinder over two full periods counts the lateral area twice, disregarding its seam of area zero.
- In an oriented chart the coefficient of the flux form of an ambient field $V$ is $V(X)\cdot(X_u\times X_v)$. Swapping the ordered parameters changes its sign, not the unsigned density. With the compatible unit normal in place of $V$ the coefficient is $J_X$.
- On Borel subsets of smooth surfaces, area is the unique nonnegative extended-valued assignment that is countably additive on each surface, gives the planar unit square value one, and satisfies $A(C)\le A(B)$ whenever $C\subseteq H(B)$ for a map between the surfaces that does not increase the length of any rectifiable curve. Both $B$ and $C$ are Borel; measurability of the entire image is not required. Here smooth change of variables is not enough: the Lipschitz area formula in charts compares image area, counted with multiplicity, to the integral of the metric Jacobian. A length-nonincreasing map has Jacobian at most one almost everywhere. Uniqueness compares with ordinary area on the plane (fixed by additivity, Euclidean isometries and the unit square), then uses patches with length distortion arbitrarily close to one.
- Inscribed triangles of vanishing mesh do not necessarily recover smooth area. On a finite circular cylinder, alternate the vertices of successive polygonal rings by a half-step: making the rings close enough vertically relative to their angular spacing gives triangulations with unbounded total area (the Schwarz lantern).

## Depends on

- [Reading lengths from a pair of parameters](length-in-parameters.md)
- [First-order contact and differentiation along a sheet](contact-and-velocity.md)
- [Riemannian volume](../../../differentiable-manifolds/riemannian-geometry/riemannian-volume/riemannian-volume.md)
- [Normalized Hausdorff measure](../../../differentiable-manifolds/riemannian-geometry/riemannian-volume/normalized-hausdorff-measure.md)

## Sources

- A. Petrunin and S. Zamora Barrera, *What is differential geometry?: curves and surfaces*, v7, [§§9D–E, pp. 86–88, especially Theorems 9.8–9.9 and the remark on polyhedral area](https://arxiv.org/pdf/2012.11814v7#page=86).
- R. Sjamaar, *Manifolds and Differential Forms*, revised 2017, [§§8.1, 8.3, pp. 102–104, 107–111](https://pi.math.cornell.edu/~sjamaar/manifolds/manifold.pdf#page=108).
- L. Sadun, *Notes on Differential Forms*, 2016, [ch. 4, §3, Exercises 2–3, pp. 30–31](https://arxiv.org/pdf/1604.07862v1#page=30).
- F. Paulin, *Introduction topologique à la géométrie*, Orsay, 2025–2026, [§8.4.1, pp. 326–327](https://www.imo.universite-paris-saclay.fr/~frederic.paulin/notescours/cours_GeometrieM1Orsay.pdf#page=326).
- For substitution on the **parameter plane**, Mathlib, [`lintegral_image_eq_lintegral_abs_det_fderiv_mul`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/MeasureTheory/Function/Jacobian.lean#L1184-L1189).
