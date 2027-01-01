# Pulling back charge from a parallel surface

Let $\Sigma$ be the smooth compact boundary of a bounded open set in $\mathbb R^3$, with outward unit normal $n$. For all sufficiently small $t>0$, the map $F_t(y)=y+t n(y)$ embeds $\Sigma$ onto a parallel surface $\Sigma_t$. Let $\kappa_1,\kappa_2$ be the eigenvalues of the tangential derivative of $n$. The positive area factor is

$$
J_t(y)=(1+t\kappa_1(y))(1+t\kappa_2(y)).
$$

These eigenvalues are the negatives of the principal curvatures when the shape operator is $S=-dn$. Write $dS$ and $dS_t$ for surface area on the two surfaces.

Fix a continuous $g\colon\Sigma\to\mathbb R$ and $b\in\{0,1\}$. On $\Sigma_t$ put $\rho_{b,t}(F_t(y))=g(y)/(tJ_t(y)^{1-b})$. Thus $b=0$ transports the charge $g\,dS/t$ and $b=1$ copies the density $g/t$. For every continuous real test function $\varphi$ on $\Sigma_t$,

$$
\int_{\Sigma_t}\varphi(z)\rho_{b,t}(z)\,dS_t(z)
=\frac1t\int_\Sigma\varphi(F_t(y))g(y)J_t(y)^b\,dS(y).
$$

## Depends on

- [Has C1 Boundary With Normal](has-c1-boundary-with-normal.md)
- [Surface measure on the boundary](../../../Biology/biophysics/weak-cahn-hilliard-darcy-tumour-models/surface-measure.md)
- [How a changing tangent space determines the shape operator](../../../Geometry/differential-geometry/curves-and-surfaces/surfaces-and-hypersurfaces/curvature-of-hypersurfaces/normal-derivative.md)
- [Parallel sheets and the radii at which they lose rank](../../../Geometry/differential-geometry/curves-and-surfaces/surfaces-and-hypersurfaces/curvature-of-hypersurfaces/parallel-sheets.md)

## Proof depends on

- [First fundamental form of an embedded surface](../../../Geometry/differential-geometry/curves-and-surfaces/surfaces-and-hypersurfaces/smooth-embedded-surface-patches/fundamental-forms-and-gauss-bonnet/first-fundamental-form-of-a-surface.md)
- [Unsigned area on one patch and across charts](../../../Geometry/differential-geometry/curves-and-surfaces/surfaces-and-hypersurfaces/smooth-embedded-surface-patches/unsigned-area.md)

## Expansion

Check global injectivity of the normal displacement for small $t$ as well as positivity of both tangential factors. Verify the surface change of variables for signed densities with the same normalization of area on both sheets.

## Sources

This result is derived here. See the [comparison theorem](two-limits-of-parallel-charge-layers.md#sources) for the source of the layer conventions.
