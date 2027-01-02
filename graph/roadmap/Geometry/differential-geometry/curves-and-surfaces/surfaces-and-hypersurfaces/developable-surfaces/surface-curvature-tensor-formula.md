# The intrinsic curvature tensor in terms of Gaussian curvature

Let $M$ be a smooth two-dimensional submanifold of $\mathbb R^3$ with the induced Euclidean metric. At $p\in M$ choose a smooth local unit normal field $N$ and set $K(p)=\det(-dN_p:T_pM\to T_pM)$. The differential takes values in $T_pM$ because $N$ has unit length and $T_pM=N(p)^\perp$. For every $u,v,w\in T_pM$,

$$
R_p(u,v)w=-K(p)\langle N(p),u\times v\rangle\bigl(N(p)\times w\bigr).
$$

The cross product uses the standard orientation of $\mathbb R^3$: $\langle a\times b,c\rangle$ is the determinant with columns $a,b,c$. The curvature tensor $R$ is that of the induced metric's Levi-Civita connection $\nabla$, with convention $R(U,V)W=\nabla_U\nabla_VW-\nabla_V\nabla_UW-\nabla_{[U,V]}W$ for smooth tangent vector fields, where $[U,V]$ is their commutator acting on smooth functions. To evaluate $(\nabla_U V)(q)$, take the covariant derivative of $V$ along any smooth curve through $q$ with initial velocity $U(q)$, at its initial parameter. In particular, $K(p)=0$ forces $R_p=0$.

## Depends on

- [Euclidean 3-space for the Fáry–Milnor theorem](../../plane-and-space-curves/f-ry-milnor-theorem/space.md)
- [First fundamental form of an embedded surface](../smooth-embedded-surface-patches/fundamental-forms-and-gauss-bonnet/first-fundamental-form-of-a-surface.md)
- [Testing acceleration in the tangent plane](../embedded-surface-geodesics/tangent-acceleration.md)
- [Sectional curvature](../../../differentiable-manifolds/riemannian-geometry/curvature-of-riemannian-manifolds/sectional-curvature.md)

## Proof depends on

- [Scalar Gauss equation for a surface in Euclidean three-space](scalar-surface-gauss-equation.md)

## Sources

- J. W. Robbin and D. A. Salamon, Introduction to Differential Geometry, ETH Zürich lecture notes, 12 January 2011 version, §4.3, Theorem 4.37, equation (4.35) and its proof, pp. 189–190, https://web.archive.org/web/20120526142843id_/http://www.math.ethz.ch:80/~salamon/PREPRINTS/diffgeo.pdf
