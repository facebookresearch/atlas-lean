# Chandrasekhar's tensor virial theorem

The second moments of the collisionless Boltzmann equation, or of the Euler equations for a self-gravitating fluid, give an exact identity relating the second time derivative of the moment-of-inertia tensor to the kinetic-energy tensor and the gravitational potential-energy tensor. In a steady state it splits the scalar virial theorem into six component equations that constrain the shapes and internal motions of galaxies and rotating stars.

Setting: Let $f(t,\mathbf x,\mathbf v)$ solve the collisionless Boltzmann equation in its self-consistent potential, $\nabla^2\Phi=4\pi G\rho$ with $\rho=\int f\,d\mathbf v$, with enough decay that all moments below are finite and boundary terms vanish. Define the mean velocity $\bar v_j$, the velocity dispersion tensor $\sigma_{jk}^2$, and

$$
I_{jk}=\int\rho x_jx_k\,d^3x,\qquad T_{jk}=\frac12\int\rho\bar v_j\bar v_k\,d^3x,\qquad \Pi_{jk}=\int\rho\sigma_{jk}^2\,d^3x,\qquad W_{jk}=-\int\rho x_j\frac{\partial\Phi}{\partial x_k}\,d^3x.
$$

**Theorem (Chandrasekhar 1969).**

1. The potential-energy tensor is symmetric and equals $W_{jk}=-\frac G2\iint\rho(\mathbf x)\rho(\mathbf x')\frac{(x_j-x_j')(x_k-x_k')}{|\mathbf x-\mathbf x'|^3}\,d^3x\,d^3x'$, with trace equal to the gravitational potential energy $W$.
2. The tensor virial theorem holds:

    $$
    \frac12\frac{d^2I_{jk}}{dt^2}=2T_{jk}+\Pi_{jk}+W_{jk}.
    $$

3. In a steady state $2K_{jk}+W_{jk}=0$ with $K_{jk}=T_{jk}+\frac12\Pi_{jk}$, and taking the trace gives the scalar virial theorem $2K+W=0$.
4. For a self-gravitating fluid with isotropic pressure $p$ and velocity field $\mathbf u$, the same identity holds with $T_{jk}=\frac12\int\rho u_ju_k$ and $\Pi_{jk}=\delta_{jk}\int p\,d^3x$.

## Depends on

- [Virial theorem for a star](../stellar-structure/virial-theorem-for-a-star.md)

## Proof depends on

- [Virial theorem for a star](../stellar-structure/virial-theorem-for-a-star.md)
- [Liouville theorem for Hamiltonian flows](../../classical-mechanics/hamiltonian-and-lagrangian-mechanics/liouville-theorem-for-hamiltonian-flows.md)

## Expansion

1. Take the zeroth and first velocity moments of the collisionless Boltzmann equation to obtain the continuity equation and the Jeans equations.
2. Multiply the Jeans equations by $x_k$, integrate over space, and symmetrize in $j,k$.
3. Use the continuity equation to identify the time-derivative term with $\frac12\ddot I_{jk}$.
4. Substitute the Newtonian potential and symmetrize the double integral to prove the formula and symmetry of $W_{jk}$.
5. Take steady states and traces to obtain $2K_{jk}+W_{jk}=0$ and $2K+W=0$.
6. Repeat with the Euler equations for a fluid to obtain the fluid form.

## Sources

- J. Binney and S. Tremaine, Galactic Dynamics, 2nd edition, Princeton University Press, 2008. ISBN 978-0-691-13027-9. Section 4.8 "The Jeans and virial equations" (virial equations, scalar virial theorem and the tensor virial theorem) and Section 2.1 (the potential-energy tensor).
- S. Chandrasekhar, Ellipsoidal Figures of Equilibrium, Yale University Press, 1969. ISBN 978-0-300-01116-6. Chapter "The virial equations" (tensor virial equations for self-gravitating fluids).
