# A sphere tangent to a face of a power cell

Let $C_i^{\pm}$ be a power cell of pairwise distinct centers $c_1,\ldots,c_N$ in $\mathbb R^m$ with positive radii, let $F$ be a [face](faces-of-a-power-cell.md) of it, of any dimension, and let $S(a,\rho)=\{x:\|x-a\|=\rho\}$ be a sphere.

**Definition.** The sphere $S(a,\rho)$ is **tangent** to the face $F$ when it is tangent to the affine hull $\operatorname{aff}F$ at a point of $F$, that is, when

$$
\rho=\operatorname{dist}(a,\operatorname{aff}F)\quad\text{and}\quad \pi_F(a)\in F,
$$

where $\pi_F(a)$ is the orthogonal projection of $a$ on $\operatorname{aff}F$, which is then the point of tangency. For a facet this is the usual tangency of a sphere to a hyperplane piece; for a vertex it says the vertex lies on the sphere.

## Depends on

- [Faces of a power cell](faces-of-a-power-cell.md).

## Sources

- K. Bezdek and R. Connelly, [*Pushing disks apart—the Kneser–Poulsen conjecture in the plane*](https://pi.math.cornell.edu/~connelly/pdf/10.1515_crll.2002.101.pdf), *J. reine angew. Math.* 553 (2002), 221–236, journal version in the copy hosted by Connelly, §6, p. 229: "each $W_{ij}$ or $W^{ij}$ is an analytic function of $t$ and $s$, when the sphere of radius $r_i(s)$ is not tangent to any of the faces of $C_i$ or $C^i$", and the definition of the region $U$ in the same paragraph; the source uses tangency to a face without defining it, and this page fixes the reading, which covers the lower-dimensional faces its phrase "any of the faces" includes.
- Tangency of a sphere to an affine subspace, as in Mathlib at the revision `fc4f59e577feb1a4956671bc04ac18aaaf8cd842` pinned by this repository's `lake-manifest.json` (statements read at that revision, each depending only on `propext`, `Classical.choice` and `Quot.sound`): `EuclideanGeometry.Sphere.IsTangentAt s p as` says $p\in s$, $p\in as$ and $as\le s.\mathrm{orthRadius}\,p$, `IsTangent s as` says there is such a point $p$, and `dist_orthogonalProjection_eq_radius_iff_isTangent` states, for a nonempty affine subspace `as` with an orthogonal projection, `dist s.center (orthogonalProjection as s.center) = s.radius ↔ s.IsTangent as`, while `isTangent_iff_isTangentAt_orthogonalProjection` states that the point of tangency is then `orthogonalProjection as s.center`.
