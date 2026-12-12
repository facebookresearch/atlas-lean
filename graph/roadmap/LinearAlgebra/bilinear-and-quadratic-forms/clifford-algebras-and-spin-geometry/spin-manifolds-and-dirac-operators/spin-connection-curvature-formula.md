# Curvature endomorphism and Ricci contraction of the spin connection

The curvature endomorphism $R^\Sigma(X, Y)$ of the Levi-Civita spin connection is the Clifford-bivector contraction of the Riemann curvature tensor, and contracting it once with Clifford multiplication yields $-\frac{1}{2}\operatorname{Ric}^\sharp(X)\cdot$ via the first Bianchi identity.

Let $(M, g)$ be an oriented $n$-dimensional Riemannian spin manifold ($n \ge 2$) with Levi-Civita connection $\nabla$, Riemann curvature tensor $R(X, Y)Z = \nabla_X \nabla_Y Z - \nabla_Y \nabla_X Z - \nabla_{[X, Y]} Z$, Ricci tensor $\operatorname{Ric}(u, v) = \sum_{i=1}^n g(R(e_i, u)v, e_i)$ (so that the unit sphere $S^n$ has $\operatorname{Ric} = (n - 1) g$ and $R_{\mathrm{scal}} = n(n - 1)$), and Riemannian Clifford multiplication $e_i \cdot e_j + e_j \cdot e_i = -2\delta_{ij}$. Let $\{e_1, \dots, e_n\}$ be a local orthonormal frame.

1. **Spin curvature endomorphism:** The curvature $R^\Sigma(X, Y) = [\nabla^\Sigma_X, \nabla^\Sigma_Y] - \nabla^\Sigma_{[X, Y]}$ of the spin connection acts on $\Sigma M$ as Clifford multiplication by the $2$-form of bivectors

$$
R^\Sigma(X, Y)\,\psi = \frac{1}{4}\sum_{i, j = 1}^n g\bigl(R(X, Y)e_i,\, e_j\bigr)\, e_i \cdot e_j \cdot \psi.
$$

2. **Ricci contraction identity:** For every tangent vector field $X$ and spinor section $\psi$, the first algebraic Bianchi identity $R(X, e_j)e_k + R(e_j, e_k)X + R(e_k, X)e_j = 0$ implies

$$
\sum_{j=1}^n e_j \cdot R^\Sigma(X, e_j)\,\psi = -\frac{1}{2}\,\operatorname{Ric}^\sharp(X) \cdot \psi,
$$

where $\operatorname{Ric}^\sharp(X) = \sum_{k=1}^n \operatorname{Ric}(X, e_k)\, e_k$.

3. **Scalar curvature contraction:** Contracting a second time yields the scalar endomorphism

$$
\frac{1}{2}\sum_{i, j = 1}^n e_i \cdot e_j \cdot R^\Sigma(e_i, e_j)\,\psi = \frac{1}{4}\, R_{\mathrm{scal}}\, \psi.
$$

## Depends on

- [Levi-Civita spin connection on the spinor bundle](levi-civita-spin-connection.md)
- [Riemann curvature endomorphism](../../../../Geometry/differential-geometry/differentiable-manifolds/riemannian-geometry/curvature-of-riemannian-manifolds/riemann-curvature.md)
- [Ricci curvature](../../../../Geometry/differential-geometry/differentiable-manifolds/riemannian-geometry/curvature-of-riemannian-manifolds/ricci.md)
- [Scalar curvature](../../../../Geometry/differential-geometry/differentiable-manifolds/riemannian-geometry/curvature-of-riemannian-manifolds/scalar-curvature.md)

## Proof depends on

- [Levi-Civita spin connection on the spinor bundle](levi-civita-spin-connection.md)
- [Riemann curvature endomorphism](../../../../Geometry/differential-geometry/differentiable-manifolds/riemannian-geometry/curvature-of-riemannian-manifolds/riemann-curvature.md)
- [Curvature two-form and Bianchi identity of a bundle connection](../../../../Geometry/differential-geometry/differentiable-manifolds/vector-bundles/local-coordinates-of-smooth-bundle-sections/chern-weil-and-characteristic-classes/curvature-two-form-and-bianchi-identity.md)
- [Ricci curvature](../../../../Geometry/differential-geometry/differentiable-manifolds/riemannian-geometry/curvature-of-riemannian-manifolds/ricci.md)
- [Scalar curvature](../../../../Geometry/differential-geometry/differentiable-manifolds/riemannian-geometry/curvature-of-riemannian-manifolds/scalar-curvature.md)

## Sources

- H. B. Lawson and M.-L. Michelsohn, [*Spin Geometry*](https://doi.org/10.1515/9781400883912), Princeton University Press, 1989, Ch. II (pp. 77–165).
- T. Friedrich, [*Dirac Operators in Riemannian Geometry*](https://doi.org/10.1090/gsm/025), Graduate Studies in Mathematics 25, AMS, 2000, Ch. 3.
