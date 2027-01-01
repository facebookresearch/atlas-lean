# Impulse of a spatial vortex system

Let an incompressible liquid of constant density $\rho>0$ fill $\mathbb R^3$. Its continuous, piecewise smooth velocity $\mathbf u$ vanishes at infinity and its bounded vorticity $\boldsymbol\omega=(\xi,\eta,\zeta)$ is confined to a bounded region. Here $\boldsymbol\omega=\nabla\times\mathbf u$ almost everywhere; jumps across interfaces are allowed. Here piecewise smooth means smooth up to the interfaces from either side, with locally finitely many smooth pieces. Write $\mathbf x=(x,y,z)$ and $dV=dx\,dy\,dz$.

Choose a ball centred at the origin containing the vorticity support in its interior. Use a single-valued exterior potential $\phi$ with $\mathbf u=-\nabla\phi$ and continuous boundary values. Let $\phi_1$ be harmonic in the ball and extend continuously to $\phi$ on the sphere. Take the impulse per unit mass generating the motion from rest to be $\mathbf f=\mathbf u+\nabla\phi_1$ inside and zero outside. Its resultant $\mathbf I=\rho\int\mathbf f\,dV$ and moment $\mathbf M=\rho\int\mathbf x\times\mathbf f\,dV$ about the origin satisfy

$$
\begin{aligned}
\mathbf I&=\frac{\rho}{2}\int\mathbf x\times\boldsymbol\omega\,dV,\\
\mathbf M&=-\frac{\rho}{2}\int\bigl((y^2+z^2)\xi,(z^2+x^2)\eta,(x^2+y^2)\zeta\bigr)\,dV.
\end{aligned}
$$

All integrals are over space.

For conservation, suppose these conditions hold throughout a time interval on which the velocity and pressure are continuous and piecewise smooth in space and time. On each smooth piece they solve the incompressible Euler equations without external forces, with continuous traces across the moving interfaces. On each compact time subinterval, take a common ball enclosing the vorticity and the far-field estimate $|\mathbf u|=O(r^{-2})$ uniformly in time, where $r=|\mathbf x|$. Then $\mathbf I$ and $\mathbf M$ are constant on that interval.

## Depends on

- [Vorticity](../../../../Analysis/partial-differential-equations/singularity-formation-for-the-euler-equations/vorticity.md)
- [Euclidean Curl](../euclidean-curl.md)
- [Is Harmonic On](../../../../Analysis/potential-theory/uniqueness-and-growth-of-harmonic-functions/amr22-problem3027/is-harmonic-on.md)

## Proof depends on

- [Poisson extension of continuous data on a Euclidean ball](../../../../Analysis/potential-theory/green-s-identities-and-green-s-functions/poisson-extension-on-a-ball.md)
- [Gauss divergence theorem (item 1)](../../../../LinearAlgebra/bilinear-and-quadratic-forms/clifford-algebras-and-spin-geometry/geometric-algebra-and-calculus/unification-of-green-stokes-divergence-and-cauchy-theorems.md) for integration by parts on the smooth pieces.

## Sources

- H. Lamb, [*Hydrodynamics*](https://archive.org/details/hydrodynamics00lamb), 6th ed. (1932), Dover printing (1945), Ch. I, Art. 6, (2), p. 4, and Art. 7, (3), p. 5; Ch. VI, Art. 119, pp. 161–162 (impulse balance and final extension); Ch. VII, Art. 145, (1), p. 202; Art. 146, (1) and the paragraph on discontinuous vorticity, p. 204; Art. 148, (7)–(8) and interface discussion, p. 209; Art. 152, (1)–(6), pp. 214–215, and final paragraph, p. 216.
