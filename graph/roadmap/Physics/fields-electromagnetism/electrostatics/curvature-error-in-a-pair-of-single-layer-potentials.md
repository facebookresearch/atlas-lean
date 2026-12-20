# Transporting charge or copying density in a double-layer limit

Let $\Sigma$ be the smooth compact boundary of a bounded region in $\mathbb R^3$, $n$ its outward unit normal and $g$ a continuous real surface density. Use the Coulomb kernel $K(x,y)=1/(4\pi|x-y|)$. For small positive $\varepsilon$, identify the outer parallel surface with $\Sigma$ by $F_\varepsilon(y)=y+\varepsilon n(y)$ and let $J_\varepsilon$ be its positive area Jacobian. Put charge density $-g/\varepsilon$ on $\Sigma$. There are two distinct limits for the combined potential, according to the density put on the outer surface at $F_\varepsilon(y)$:

- For $g(y)/(\varepsilon J_\varepsilon(y))$, the limit is the dipole potential $D_g(x)=\int_\Sigma g(y)\,n(y)\cdot\nabla_y K(x,y)\,dS(y)$.
- For $g(y)/\varepsilon$, the limit is $D_g(x)+\int_\Sigma K(x,y)g(y)H(y)\,dS(y)$, with $H=\operatorname{tr}(dn|_{T\Sigma})$. Thus $H=2/R$ on the outward sphere of radius $R$; no division by two is included.

Both limits hold in every $C^k$ norm on compact subsets disjoint from $\Sigma$, with error $O(\varepsilon)$ for each fixed compact set and $k$. In particular, for $g=1$ on a sphere the first limit is zero outside the sphere, whereas the second is $2R/|x|$ there when the sphere is centered at zero. No boundary trace at a point on the layer is asserted.

## Depends on

- [Has C1 Boundary With Normal](has-c1-boundary-with-normal.md): the outward unit normal $n$.
- [Free-space fundamental solution of the negative Laplacian](../../../Analysis/potential-theory/green-s-identities-and-green-s-functions/free-space-fundamental-solution.md): the sign and units are fixed by $-\Delta K=\delta$; integrating $K$ against a surface charge gives its single-layer potential.
- [Surface measure on the boundary](../../../Biology/biophysics/weak-cahn-hilliard-darcy-tumour-models/surface-measure.md): the surface measure $dS$, the case $d=3$.
- [How a changing tangent space determines the shape operator](../../../Geometry/differential-geometry/curves-and-surfaces/surfaces-and-hypersurfaces/curvature-of-hypersurfaces/normal-derivative.md): $H$ is the trace of $dn$, the negative of the trace of the shape operator $S=-dn$ of the linked page.
- [Parallel sheets and the radii at which they lose rank](../../../Geometry/differential-geometry/curves-and-surfaces/surfaces-and-hypersurfaces/curvature-of-hypersurfaces/parallel-sheets.md): the parallel surface $F_\varepsilon$ and its area factor. With $N=n$ and $t=\varepsilon$, its $k_i$ are the negatives of the eigenvalues $\kappa_1,\kappa_2$ of $dn$ used here, so $J_\varepsilon=(1+\varepsilon\kappa_1)(1+\varepsilon\kappa_2)$.

## Proof depends on

- [First fundamental form of an embedded surface](../../../Geometry/differential-geometry/curves-and-surfaces/surfaces-and-hypersurfaces/smooth-embedded-surface-patches/fundamental-forms-and-gauss-bonnet/first-fundamental-form-of-a-surface.md): area elements of $\Sigma$ and of the parallel surface.
- [Potential and field of an electric dipole](electric-dipole-potential.md): the dipole limit of a pair of opposite charges.
- [Newton's shell theorem](../../classical-mechanics/gravitation-and-orbits/newtonian-potential-of-a-point-mass/shell-theorem.md): the exterior potential of a uniform spherical shell, for the sphere example.

## Expansion

- Change of variables for surface integrals under the parallel-surface map $F_\varepsilon$, with area factor $J_\varepsilon$.
- Uniform Taylor bounds in the source point, after any fixed number of observation derivatives, for $K$ away from the diagonal.
- Differentiation under the integral sign over a compact surface.
- Vanishing of the exterior double-layer potential of a constant density, by the divergence theorem.

## Sources

- Victor Ivrii, [*Partial Differential Equations*](https://www.math.toronto.edu/ivrii/PDE-textbook/PDE-textbook.pdf#page=264), University of Toronto APM346, snapshot of 7 June 2021 (PDF © 2026, read 11 December 2026), §7.2, (7.2.9), Definition 7.2.2 and Remark 7.2.2, printed p. 254, for the single and double layers and the idea of a pair of parallel charge layers. The main result is derived here.
