# Grad–Shafranov equation in barotropic stars

Consider a static, axisymmetric magnetostatic equilibrium of ideal MHD. Use cylindrical coordinates $(r,\phi,z)$ with $r>0$ and azimuthal unit vector $e_\phi$. All scalar fields and cylindrical components are independent of $\phi$. Assume $C^1$ density $\rho>0$, gravitational potential $\Phi$ and gas pressure $p=P(\rho)$, where the barotrope $P$ is $C^1$ on the positive reals. Let $\mu_0>0$ be constant permeability.

Use a poloidal flux function $\psi(r,z)$ of class $C^2$ on an open meridional region and prescribe the toroidal profile $F$ of class $C^1$ on an open interval containing the flux values. Take

$$
B=\frac{\nabla\psi\times e_\phi+F(\psi)e_\phi}{r}.
$$

**Theorem.** Locally about each point with $\nabla\psi\ne0$, the magnetic acceleration $(J\times B)/\rho$, with $J=(\nabla\times B)/\mu_0$, equals $\nabla(H\circ\psi)$ for a $C^1$ function $H$ on an interval of flux values. On that neighbourhood $\psi$ satisfies the elliptic equation

$$
r\,\partial_r\!\left(\frac{1}{r}\partial_r\psi\right)+\partial_z^2\psi
+F(\psi)F'(\psi)+\mu_0\rho r^2 H'(\psi)=0.
$$

Primes denote derivatives in the flux argument. In the force-free case the equation has only the first three terms. The local statement makes no identification between separated surfaces carrying the same flux value.

## Depends on

- [Magnetostatic balance with gravity](magnetostatic-equilibrium.md)
- [Force-free fields](force-free-fields.md)

## Proof depends on

- [Implicit function theorem for a local flux chart](../../../Analysis/real-functions/multivariable-calculus/inverse-and-implicit-functions/exists-unique-implicit-graph.md)

## Sources

- C. Armaza, A. Reisenegger and J. A. Valdivia, [*On Magnetic Equilibria in Barotropic Stars*](https://iopscience.iop.org/article/10.1088/0004-637X/802/2/121/pdf), Astrophys. J. 802 (2015), 121, §2, p. 2, (2)–(5) and the profile assumption after (5); §2.2, p. 3, through (12), before prescribing a spherical density. Their $\alpha,\beta$ are $\psi,F$ here. We use cylindrical radius for their $r\sin\theta$ and SI magnetic units: $H$ is the potential for magnetic acceleration, called $\chi/(4\pi)$ in their Gaussian convention. We work on regular flux patches so that flux is a local coordinate.
- G. I. Ogilvie, [*Astrophysical fluid dynamics*](https://www.cambridge.org/core/journals/journal-of-plasma-physics/article/astrophysical-fluid-dynamics/8B7C81A038428F3A4D5B7F27177FB7C0), J. Plasma Phys. 82 (2016), 205820301, §9.2, pp. 50–51, (9.2)–(9.6), for the field convention; Example A.9(i), p. 88, (A 12)–(A 13), for the force-free case.
- G. Voisin, [*Twisted magnetar magnetospheres: a class of semi-analytical force-free non-rotating solutions*](https://www.cambridge.org/core/journals/journal-of-plasma-physics/article/twisted-magnetar-magnetospheres-a-class-of-semianalytical-forcefree-nonrotating-solutions/6AE4B76439AC99DFBCB76280BFE29FFD), J. Plasma Phys. 92 (2026), E33, §2, pp. 2–3, (2.3)–(2.7), for the force-free reduction in spherical coordinates.
