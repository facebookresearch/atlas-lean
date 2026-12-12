# A sphere tangent to a face of a power cell

Let $C_i^{\pm}$ be a power cell of pairwise distinct centers $c_1,\ldots,c_N$ in $\mathbb R^m$ with positive radii, let $F$ be a [face](faces-of-a-power-cell.md) of it, of any dimension, and let $S(a,\rho)=\{x:\|x-a\|=\rho\}$ be a sphere.

**Definition.** The sphere $S(a,\rho)$ is **tangent** to the face $F$ when

$$
\rho=\operatorname{dist}(a,\operatorname{aff}F)\quad\text{and}\quad \pi_F(a)\in F,
$$

where $\operatorname{aff}F$ is the affine hull of $F$ and $\pi_F(a)$ the orthogonal projection of $a$ on it. Equivalently: the sphere meets $\operatorname{aff}F$ in the single point $\pi_F(a)$, and that point lies in the face. For a wall, a face of dimension $m-1$, this is the usual tangency of a sphere to a hyperplane piece; for a vertex it says the vertex lies on the sphere.

## Depends on

- [Faces of a power cell](faces-of-a-power-cell.md).

## Sources

- K. Bezdek and R. Connelly, [*Pushing disks apart—the Kneser–Poulsen conjecture in the plane*](https://pi.math.cornell.edu/~connelly/pdf/10.1515_crll.2002.101.pdf), *J. reine angew. Math.* 553 (2002), 221–236, journal version in the copy hosted by Connelly, §6, p. 229: "each $W_{ij}$ or $\bar W_{ij}$ is an analytic function of $t$ and $s$, when the sphere of radius $r_i(s)$ is not tangent to any of the faces of $C_i$ or $\bar C_i$", and the definition of the region $U$ in the same paragraph; the source uses tangency to a face without defining it, and this page fixes the reading, which covers the lower-dimensional faces its phrase "any of the faces" includes.
