# Mouhot–Villani nonlinear Landau damping theorem

Small analytic perturbations of a linearly stable spatially homogeneous equilibrium of the Vlasov equation on the torus relax without collisions: the force field decays exponentially and the distribution function converges weakly to a new homogeneous equilibrium. This nonlinear version of Landau damping covers both Coulomb and Newton interactions, the latter on boxes smaller than the Jeans length.

Setting: On the torus $\mathbb T^d=\mathbb R^d/(L\mathbb Z)^d$ consider the Vlasov equation

$$
\partial_tf+\mathbf v\cdot\nabla_{\mathbf x}f-\left(\nabla W*\rho\right)\cdot\nabla_{\mathbf v}f=0,\qquad \rho(t,\mathbf x)=\int_{\mathbb R^d}f\,d\mathbf v,
$$

with an interaction potential $W$ whose Fourier coefficients satisfy $|\hat W(k)|\le C|k|^{-2}$; this includes the Coulomb and Newton potentials. Let $f^0(\mathbf v)$ be a spatially homogeneous equilibrium that is analytic with exponentially decaying derivatives and satisfies the linear stability condition (L) of Mouhot–Villani, a quantitative Penrose-type condition on the Laplace transform of the kernel $t\mapsto\hat W(k)\,|k|^2\,t\,\widehat{f^0}(kt)$ for all $k\in\mathbb Z^d\setminus\{0\}$. For the Newton interaction, condition (L) holds for a Maxwellian when $L$ is smaller than the Jeans length.

**Theorem (Landau 1946; Mouhot–Villani 2011).** There is $\varepsilon>0$ such that, for every initial datum $f_i(\mathbf x,\mathbf v)$ with $\|f_i-f^0\|\le\varepsilon$ in the analytic norm of Mouhot–Villani, the solution $f(t)$ exists globally and there are analytic profiles $g_{\pm\infty}(\mathbf x,\mathbf v)$, with spatial means $f_{\pm\infty}(\mathbf v)=L^{-d}\int_{\mathbb T^d}g_{\pm\infty}(\mathbf x,\mathbf v)\,d\mathbf x$, such that, as $t\to\pm\infty$,

1. $f(t,\mathbf x+\mathbf vt,\mathbf v)\to g_{\pm\infty}(\mathbf x,\mathbf v)$ in analytic norms, and $f(t)$ converges weakly to $f_{\pm\infty}$;
2. $\rho(t,\cdot)\to\int f_{\pm\infty}\,d\mathbf v$ and the force field $\nabla W*\rho(t)\to0$, both exponentially fast in analytic norms.

## Depends on

- [Jeans theorem for collisionless equilibria](jeans-theorem-collisionless-equilibria.md)
- [Jeans instability of a uniform medium](jeans-instability-of-a-uniform-medium.md)

## Proof depends on

- [Jeans theorem for collisionless equilibria](jeans-theorem-collisionless-equilibria.md)

## Expansion

1. Show that every spatially homogeneous $f^0(\mathbf v)$ is a steady solution and linearize about it.
2. Solve the linearized problem by Laplace–Fourier transform, and prove exponential decay of the nonzero spatial Fourier modes of the density under condition (L), recovering linear Landau damping. The spatial mean of the density is conserved.
3. Relate condition (L) for the gravitational interaction to the Jeans criterion through the Jeans swindle on the torus.
4. Define the hybrid analytic norms in $(\mathbf x,\mathbf v)$ with time-dependent gliding regularity adapted to free transport.
5. Run a Newton-type iteration, controlling the reaction term created by plasma echoes through time-response estimates, and close the scheme with a loss of analyticity radius.
6. Pass to the limit to obtain scattering to $g_{\pm\infty}$ and exponential decay of the field.

## Sources

- C. Mouhot and C. Villani, "On Landau damping," Acta Mathematica 207 (2011), 29–201. DOI: 10.1007/s11511-011-0068-9. Main theorem on nonlinear Landau damping, including the gravitational case.
- J. Binney and S. Tremaine, Galactic Dynamics, 2nd edition, Princeton University Press, 2008. ISBN 978-0-691-13027-9. Section 5.2 "The response of homogeneous systems" (Jeans swindle and damped solutions in stellar systems).
