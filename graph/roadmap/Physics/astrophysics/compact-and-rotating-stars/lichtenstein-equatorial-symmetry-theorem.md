# Lichtenstein's equatorial symmetry theorem for rotating self-gravitating fluids

Every equilibrium figure of a uniformly rotating, homogeneous, self-gravitating incompressible fluid is mirror-symmetric about a plane perpendicular to the rotation axis. The theorem explains why rotating stars and planets have an equatorial plane without assuming it, and its proof is an early instance of the moving-plane reflection method.

Setting: A homogeneous incompressible fluid of density $\rho>0$ occupies a bounded connected open set $D\subset\mathbb R^3$ with $C^1$ boundary and rotates rigidly with angular velocity $\Omega$ about the $z$-axis. Its gravitational potential (positive convention) is $U(x)=G\rho\int_D|x-y|^{-1}dy$. The figure is in equilibrium if there is a pressure $p\ge0$ in $D$ with $p=0$ on $\partial D$ and $\nabla p=\rho\nabla\left(U+\frac12\Omega^2(x_1^2+x_2^2)\right)$ in $D$; equivalently $U+\frac12\Omega^2(x_1^2+x_2^2)$ is constant on $\partial D$ and exceeds that constant in $D$.

**Theorem (Lichtenstein).** Every such equilibrium figure has a plane of symmetry perpendicular to the rotation axis: there is $z_0\in\mathbb R$ such that $(x_1,x_2,x_3)\in D$ if and only if $(x_1,x_2,2z_0-x_3)\in D$.

## Depends on

- [Shell theorem](../../classical-mechanics/gravitation-and-orbits/newtonian-potential-of-a-point-mass/shell-theorem.md)

## Proof depends on

None.

## Expansion

1. Define the Newtonian potential of a homogeneous body and prove $U\in C^1(\mathbb R^3)$ with $\nabla^2U=-4\pi G\rho$ in $D$.
2. Reformulate equilibrium as the free-boundary condition that $U+\frac12\Omega^2(x_1^2+x_2^2)$ is constant on $\partial D$.
3. For $\lambda\in\mathbb R$ let $T_\lambda$ be reflection in the plane $x_3=\lambda$ and $D_\lambda=D\cap\{x_3>\lambda\}$; for large $\lambda$ the set $D_\lambda$ is empty.
4. Decrease $\lambda$ while $T_\lambda(D_\lambda)\subset D$ and compare $U$ at $x$ and $T_\lambda x$ using $|x-y|<|x-T_\lambda y|$ for $x,y$ on the same side of the plane.
5. At the critical value $\lambda=z_0$ show that strict inclusion contradicts the constancy of the effective potential on $\partial D$, so $T_{z_0}(D_{z_0})$ equals the lower part of $D$.

## Sources

- L. Lichtenstein, Gleichgewichtsfiguren rotierender Flüssigkeiten, Springer, Berlin, 1933. Monograph treatment of equilibrium figures of rotating fluids, including the existence of an equatorial plane of symmetry.
- J.-L. Tassoul, Theory of Rotating Stars, Princeton Series in Astrophysics, Princeton University Press, 1978; Princeton Legacy Library reprint ISBN 978-1-4008-6898-8. Chapter on general mechanical properties of stars in permanent rotation, including Lichtenstein's symmetry theorem.
