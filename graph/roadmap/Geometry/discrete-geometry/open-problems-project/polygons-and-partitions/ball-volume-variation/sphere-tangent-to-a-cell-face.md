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
- Tangency of a sphere to an affine subspace, as in Mathlib at the revision `fc4f59e577feb1a4956671bc04ac18aaaf8cd842` pinned by this repository's `lake-manifest.json` (module `Mathlib.Geometry.Euclidean.Sphere.Tangent`; statements read at that revision, each depending only on `propext`, `Classical.choice` and `Quot.sound`). A sphere $S$ with center $a$ and radius $\rho$ is tangent to an affine subspace $A$ at a point $p$ when $p\in S\cap A$ and $A$ lies in the hyperplane through $p$ orthogonal to the radius $p-a$ (`EuclideanGeometry.Sphere.IsTangentAt`), and tangent to $A$ when it is tangent at some point (`IsTangent`). For a nonempty affine subspace $A$ with an orthogonal projection $\pi_A$, the sphere is tangent to $A$ if and only if $\operatorname{dist}(a,\pi_A(a))=\rho$ (`dist_orthogonalProjection_eq_radius_iff_isTangent`), and then the point of tangency is $\pi_A(a)$ (`isTangent_iff_isTangentAt_orthogonalProjection`).
