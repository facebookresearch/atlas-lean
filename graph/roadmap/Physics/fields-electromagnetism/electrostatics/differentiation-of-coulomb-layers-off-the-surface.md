# Differentiating Coulomb layers away from the surface

Let $\Sigma$ be the smooth compact boundary of a bounded open set in $\mathbb R^3$ with outward unit normal $n$ and surface measure $dS$. For continuous real densities $a,c$ on $\Sigma$, use $K(x,y)=1/(4\pi|x-y|)$ and put

$$
U(x)=\int_\Sigma \bigl(a(y)K(x,y)+c(y)n(y)\cdot\nabla_y K(x,y)\bigr)\,dS(y),
\qquad x\notin\Sigma.
$$

Then $U$ is smooth on $\mathbb R^3\setminus\Sigma$. For every triple $\alpha$ of nonnegative integers, the corresponding coordinate derivative in $x$ satisfies

$$
\partial_x^\alpha U(x)=
\int_\Sigma\bigl(a(y)\partial_x^\alpha K(x,y)
+c(y)n(y)\cdot\nabla_y\partial_x^\alpha K(x,y)\bigr)\,dS(y).
$$

Either density can vanish identically. The formula concerns points off the surface and asserts no boundary trace.

## Depends on

- [Has C1 Boundary With Normal](has-c1-boundary-with-normal.md)
- [Surface measure on the boundary](../../../Biology/biophysics/weak-cahn-hilliard-darcy-tumour-models/surface-measure.md)
- [Free-space fundamental solution of the negative Laplacian](../../../Analysis/potential-theory/green-s-identities-and-green-s-functions/free-space-fundamental-solution.md)
- [Single and double layers of harmonic boundary data](../../../Analysis/potential-theory/green-s-identities-and-green-s-functions/single-and-double-layers-of-harmonic-data.md), for the sign of the double layer

## Proof depends on

- [Parameter derivative of an integral under a dominated derivative](../../../MeasureTheory/integration/differentiation-under-the-integral-sign/parameter-derivative-of-an-integral-under-a-dominated-derivative.md)
- [Unsigned area on one patch and across charts](../../../Geometry/differential-geometry/curves-and-surfaces/surfaces-and-hypersurfaces/smooth-embedded-surface-patches/unsigned-area.md)

## Expansion

Check the integrable bounds for successive derivatives on a neighborhood of each observation point and the commutation of source and observation derivatives there. The verification must use only continuity of the densities.

## Sources

This result is derived here. See the [comparison theorem](two-limits-of-parallel-charge-layers.md#sources) for the source of the layer conventions.
