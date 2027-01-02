# Scalar Gauss equation for a surface in Euclidean three-space

Let $M$ be a smooth two-dimensional submanifold of $\mathbb R^3$ with the metric obtained by restricting the Euclidean inner product to its tangent planes. Fix $p\in M$ and a smooth unit normal field $N$ near $p$, so that $N(q)$ is a unit vector perpendicular to $T_qM$. Set $b_p(u,v)=-\langle dN_p(u),v\rangle$ for $u,v\in T_pM$. Then for all $u,v,w,z\in T_pM$,

$$
\langle R_p(u,v)w,z\rangle=b_p(u,z)b_p(v,w)-b_p(u,w)b_p(v,z).
$$

Here $R$ is the curvature tensor of the induced metric's Levi-Civita connection $\nabla$, with convention $R(U,V)W=\nabla_U\nabla_VW-\nabla_V\nabla_UW-\nabla_{[U,V]}W$ for smooth tangent vector fields $U,V,W$. The Lie bracket $[U,V]$ is their commutator acting on smooth functions. To evaluate $(\nabla_U V)(q)$, take the covariant derivative of $V$ along any smooth curve through $q$ with initial velocity $U(q)$, at its initial parameter.

## Depends on

- [Euclidean 3-space for the Fáry–Milnor theorem](../../plane-and-space-curves/f-ry-milnor-theorem/space.md)
- [First fundamental form of an embedded surface](../smooth-embedded-surface-patches/fundamental-forms-and-gauss-bonnet/first-fundamental-form-of-a-surface.md)
- [Testing acceleration in the tangent plane](../embedded-surface-geodesics/tangent-acceleration.md)
- [Sectional curvature](../../../differentiable-manifolds/riemannian-geometry/curvature-of-riemannian-manifolds/sectional-curvature.md)

## Proof depends on

None.

## Sources

- J. W. Robbin and D. A. Salamon, Introduction to Differential Geometry, ETH Zürich lecture notes, 12 January 2011 version, §4.3, proof of Theorem 4.37, equation (4.36), p. 189, https://web.archive.org/web/20120526142843id_/http://www.math.ethz.ch:80/~salamon/PREPRINTS/diffgeo.pdf
