# A constant double layer vanishes outside the region

Let $\Omega\subset\mathbb R^3$ be bounded and open with smooth compact boundary $\Sigma$, outward unit normal $n$ and surface area $dS$. Put $K(x,y)=1/(4\pi|x-y|)$. For every constant $c\in\mathbb R$ and every $x\in\mathbb R^3\setminus\overline\Omega$,

$$
D_c(x)=\int_\Sigma c\,n(y)\cdot\nabla_y K(x,y)\,dS(y)=0.
$$

The integral includes every boundary component with the normal pointing out of $\Omega$. No value on the boundary is asserted.

## Depends on

- [Has C1 Boundary With Normal](has-c1-boundary-with-normal.md)
- [Free-space fundamental solution of the negative Laplacian](../../../Analysis/potential-theory/green-s-identities-and-green-s-functions/free-space-fundamental-solution.md)
- [Surface measure on the boundary](../../../Biology/biophysics/weak-cahn-hilliard-darcy-tumour-models/surface-measure.md)
- [Single and double layers of harmonic boundary data](../../../Analysis/potential-theory/green-s-identities-and-green-s-functions/single-and-double-layers-of-harmonic-data.md), for the sign of the double layer

## Proof depends on

- [Divergence theorem for fields continuously differentiable up to the boundary](../../../Analysis/potential-theory/green-s-identities-and-green-s-functions/divergence-theorem-up-to-the-boundary.md)
- [The function 1/|x| is harmonic on ℝ³ away from the origin](../../../Analysis/potential-theory/fundamental-solutions-of-the-laplacian/laplacian-inv-norm-eq-zero.md)

## Expansion

Check the hypotheses of the divergence theorem for the source gradient on the entire closed region. The argument requires that the pole be outside the closure.

## Sources

This result is derived here. See the [comparison theorem](two-limits-of-parallel-charge-layers.md#sources) for the source of the layer conventions.
