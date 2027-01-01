# Kinetic energy of a spatial vortex system

In an incompressible liquid of constant density $\rho>0$ filling $\mathbb R^3$, suppose the velocity $\mathbf u$ is continuous and piecewise smooth, vanishes at infinity and has bounded, compactly supported vorticity $\boldsymbol\omega$. Its relation $\boldsymbol\omega=\nabla\times\mathbf u$ holds almost everywhere, allowing vorticity jumps at interfaces. Here piecewise smooth means smooth up to the interfaces from either side, with locally finitely many smooth pieces. With $\mathbf x,\mathbf y$ position vectors and all volume integrals over $\mathbb R^3$, the kinetic energy $T$ satisfies

$$
\begin{aligned}
T&=\frac{\rho}{2}\int |\mathbf u(\mathbf x)|^2\,d^3x\\
&=\frac{\rho}{8\pi}\iint
\frac{\boldsymbol\omega(\mathbf x)\cdot\boldsymbol\omega(\mathbf y)}{|\mathbf x-\mathbf y|}\,d^3x\,d^3y\\
&=\rho\int \mathbf u(\mathbf x)\cdot\bigl(\mathbf x\times\boldsymbol\omega(\mathbf x)\bigr)\,d^3x.
\end{aligned}
$$

For conservation, suppose these conditions hold throughout a time interval on which the velocity and pressure are continuous and piecewise smooth in space and time. On each smooth piece they solve the incompressible Euler equations without external forces, with continuous traces across the moving interfaces. On each compact time subinterval, take a common ball enclosing the vorticity. At large $r=|\mathbf x|$, take the pressure bounded and $|\mathbf u|=O(r^{-3})$, uniformly in time. Then $T$ is constant on that interval.

## Depends on

- [Vorticity](../../../../Analysis/partial-differential-equations/singularity-formation-for-the-euler-equations/vorticity.md)
- [Euclidean Curl](../euclidean-curl.md)

## Proof depends on

- [Gauss divergence theorem (item 1)](../../../../LinearAlgebra/bilinear-and-quadratic-forms/clifford-algebras-and-spin-geometry/geometric-algebra-and-calculus/unification-of-green-stokes-divergence-and-cauchy-theorems.md) for integration by parts.
- [Local smooth approximation of Sobolev functions by mollification](../../../../Analysis/function-spaces/sobolev-spaces-and-variational-foundations/friedrichs-mollifier-sobolev-approximation.md) applied locally to the velocity.
- [Biot–Savart velocity recovery](../biot-savart-velocity-from-vorticity.md) for the smoothed fields.
- [Local integrability of the Newtonian and logarithmic kernels](../../../../Analysis/potential-theory/fundamental-solutions-of-the-laplacian/newtonian-potentials-of-volume-sources/local-integrability-of-the-newtonian-and-logarithmic-kernels.md) in dimension three.

## Sources

- H. Lamb, [*Hydrodynamics*](https://archive.org/details/hydrodynamics00lamb), 6th ed. (1932), Dover printing (1945), Ch. I, Art. 6, (2), p. 4, and Art. 7, (3), p. 5; Art. 10, (2)–(3), p. 8; Ch. VII, Art. 146, (1) and the paragraph on discontinuous vorticity, p. 204; Art. 148, (7)–(8), p. 209; Art. 150, (4), p. 212; Art. 152, opening, p. 214; Art. 153, (1)–(5) and (7), pp. 216–218.
