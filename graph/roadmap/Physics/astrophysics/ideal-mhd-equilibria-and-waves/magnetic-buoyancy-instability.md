# Instability thresholds for magnetic buoyancy

Let $a<b$ be real. In the layer $a\le z\le b$ with unbounded horizontal coordinates $x,y$, take a static, compressible perfect gas in ideal MHD. There is no diffusion, rotation or self-gravity. Use upward height $z$, gravity $-g e_z$, a horizontal field $B(z)e_y$ and constants $g,\mu_0>0$, $\gamma>1$ (gravity magnitude, permeability and adiabatic exponent). The vectors $e_y,e_z$ are Cartesian unit vectors. Assume $C^1$ profiles of density $\rho>0$, pressure $p>0$ and real $B$ in magnetostatic balance:

$$
(p+B^2/(2\mu_0))'=-\rho g,
$$

where primes denote height derivatives.

In the linear energy test a trial displacement represents an infinitesimal adiabatic perturbation. It has horizontal factor $e^{i(k_x x+k_y y)}$, with $i^2=-1$, arbitrary $k_x,k_y\in\mathbb R$, and amplitude $\xi=(\xi_x,\xi_y,\xi_z)\in C^1([a,b];\mathbb C^3)$ with $\xi_z(a)=\xi_z(b)=0$. Set $M=B^2/\mu_0$, $D=\gamma p+M$ and write the total pressure perturbation as

$$
\delta\Pi=\rho g\xi_z+i k_y M\xi_y-D(i k_x\xi_x+i k_y\xi_y+\xi_z').
$$

Assume instability in a class of horizontal wavevectors is equivalent to existence of a vector in that class and a trial displacement making the following integral negative:

$$
\int_a^b\left(
\frac{|\delta\Pi|^2-|\rho g\xi_z+i k_y M\xi_y|^2}{D}
+M k_y^2 |\xi|^2-g\rho'|\xi_z|^2
\right)\,dz.
$$

Here $|\xi|^2$ sums the three squared component moduli.

**Theorem.** Interchange instability ($k_y=0$) occurs exactly when at some $z\in(a,b)$,

$$
-\frac{\rho'}{\rho}<\frac{\rho g}{\gamma p+B^2/\mu_0}.
$$

If this strict inequality holds nowhere, instability with $k_y\ne0$ occurs exactly when at some $z\in(a,b)$,

$$
-\frac{\rho'}{\rho}<\frac{\rho g}{\gamma p}.
$$

## Depends on

- [Magnetostatic balance with gravity](magnetostatic-equilibrium.md)
- [Magnetic pressure and tension](magnetic-pressure-and-tension.md)

## Proof depends on

- [Smooth cutoff supported inside a prescribed neighbourhood](../../../Analysis/calculus-in-normed-spaces/smooth-maps/bumps-supported-in-a-prescribed-neighbourhood/a-smooth-compactly-supported-cutoff.md)

## Sources

- G. I. Ogilvie, [*Astrophysical fluid dynamics*](https://www.cambridge.org/core/journals/journal-of-plasma-physics/article/astrophysical-fluid-dynamics/8B7C81A038428F3A4D5B7F27177FB7C0), J. Plasma Phys. 82 (2016), 205820301, p. 29, (5.5), for $\delta\Pi$; Example A.25, pp. 94–95, (A 55)–(A 58), for the conditional energy test and both thresholds. We choose impermeable boundaries to annul the endpoint term in (A 56).
- F. Wilczyński, D. W. Hughes and E. Kersalé, [*Magnetic buoyancy instability and the anelastic approximation: regime of validity and relationship with compressible and Boussinesq descriptions*](https://www.cambridge.org/core/journals/journal-of-fluid-mechanics/article/magnetic-buoyancy-instability-and-the-anelastic-approximation-regime-of-validity-and-relationship-with-compressible-and-boussinesq-descriptions/2EBC2238601C87C4EEF1AC852454D8BA), J. Fluid Mech. 942 (2022), A46, §1, pp. 2–3, (1.4)–(1.5), reporting Newcomb's interchange criterion and the three-dimensional necessary condition for positive field strength; §3.1, pp. 14–16, (3.1), (3.4)–(3.13) and the wall conditions. Their depth increases downwards. See also §6, p. 28, (6.16) and the next paragraph for the compressible energy functional and its minimisation, distinct from the anelastic calculation.
