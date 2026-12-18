# The spherical Jeans equation and the mass estimator

For a steady, non-rotating, spherically symmetric collisionless tracer population, the Jeans equation $d(\nu\sigma_r^2)/dr + 2\beta\nu\sigma_r^2/r = -\nu\, d\Phi/dr$ expresses the enclosed mass through the tracer density, radial dispersion and anisotropy.

Let $\Phi$ be a spherically symmetric potential, continuously differentiable on $(0, \infty)$, and let $f(x, v) \ge 0$ be a time-independent solution of the collisionless Boltzmann equation $v\cdot\nabla_x f - \nabla\Phi\cdot\nabla_v f = 0$ that is invariant under rotations, even under $v \mapsto -v$ in the tangential directions (no rotation), continuously differentiable, and decays in $v$ fast enough that its moments up to second order converge and may be differentiated under the integral. Let $\nu(r) = \int f\, d^3v > 0$, $\sigma_r^2 = \overline{v_r^2}$, $\sigma_\theta^2 = \overline{v_\theta^2}$, $\sigma_\varphi^2 = \overline{v_\varphi^2}$ be its density and second moments, with $\sigma_r > 0$, and $\beta = 1 - (\sigma_\theta^2 + \sigma_\varphi^2)/(2\sigma_r^2)$ the anisotropy. Then on $(0, \infty)$

$$\frac{d(\nu\sigma_r^2)}{dr} + \frac{2\beta}{r}\,\nu\sigma_r^2 = -\nu\,\frac{d\Phi}{dr},$$

and if $\Phi$ is the potential of a spherical density with enclosed mass $M(<r)$,

$$M(<r) = -\frac{r\,\sigma_r^2}{G}\Big(\frac{d\ln\nu}{d\ln r} + \frac{d\ln\sigma_r^2}{d\ln r} + 2\beta\Big).$$

Since $\beta(r)$ enters linearly, the same $\nu$ and $\sigma_r$ are consistent with different masses for different anisotropy profiles (the mass–anisotropy degeneracy).

## Depends on

- [Gravitational field and circular velocity of a spherical mass distribution](circular-velocity-of-a-spherical-mass-distribution.md)

## Proof depends on

- [Gravitational field and circular velocity of a spherical mass distribution](circular-velocity-of-a-spherical-mass-distribution.md)
- [The collisionless Boltzmann equation](collisionless-boltzmann-equation.md)
- [Hamiltonian Vector Field](../../classical-mechanics/hamiltonian-and-lagrangian-mechanics/hamiltonian-vector-field.md)

## Expansion

A good expansion adds two pages: (1) the collisionless Boltzmann equation for the phase-space density of a system of stars moving in a smooth potential, stated as a transport equation along the Hamiltonian flow; (2) the general Jeans equations, its velocity moments, $\partial_t\nu + \nabla\cdot(\nu\bar v) = 0$ and $\partial_t(\nu\bar v_j) + \partial_i(\nu\overline{v_iv_j}) = -\nu\,\partial_j\Phi$, obtained by integrating against $1$ and $v_j$ and dropping boundary terms in $v$. The spherical form then follows by writing the second equation in spherical coordinates, using that the mixed moments $\overline{v_rv_\theta}$, $\overline{v_rv_\varphi}$ vanish by symmetry and that $\bar v = 0$; the mass formula uses $d\Phi/dr = G M(<r)/r^2$.

- Prove that in spherical coordinates $\vec q = (r, \varphi, \theta)$ with momenta $p_r = v_r$, $p_\varphi = r\sin\theta\,v_\varphi$ and $p_\theta = r\,v_\theta$, and [Hamiltonian](../../classical-mechanics/hamiltonian-and-lagrangian-mechanics/hamiltonian-vector-field.md) $H = \tfrac12\big(p_r^2 + p_\theta^2/r^2 + p_\varphi^2/(r^2\sin^2\theta)\big) + \Phi(r)$, the time-independent [collisionless Boltzmann equation](collisionless-boltzmann-equation.md) in canonical coordinates reads $p_r\,\partial_r f + (p_\theta/r^2)\,\partial_\theta f + \big(p_\varphi/(r^2\sin^2\theta)\big)\,\partial_\varphi f - \big(d\Phi/dr - p_\theta^2/r^3 - p_\varphi^2/(r^3\sin^2\theta)\big)\,\partial_{p_r} f + \big(p_\varphi^2\cos\theta/(r^2\sin^3\theta)\big)\,\partial_{p_\theta} f = 0$ (Bovy, 2026, §5.4.2, Equations (5.41)–(5.43)).
- Prove that multiplying this equation by $p_r$ and integrating over all momenta, using $dp_r\,dp_\varphi\,dp_\theta = r^2\sin\theta\,dv_r\,dv_\varphi\,dv_\theta$ and integration by parts in the momenta, gives $\partial_r(r^2\sin\theta\,\nu\,\overline{v_r^2}) + r\,\partial_\theta(\sin\theta\,\nu\,\overline{v_rv_\theta}) + r\,\partial_\varphi(\nu\,\overline{v_rv_\varphi}) + r^2\sin\theta\,\nu\,\big(d\Phi/dr - \overline{v_\theta^2}/r - \overline{v_\varphi^2}/r\big) = 0$ (stated without proof in Bovy, 2026, §5.4.2, Equation (5.44)).
- Prove that $\overline{v_rv_\theta} = \overline{v_rv_\varphi} = 0$, so that the equation reduces to $d(\nu\,\overline{v_r^2})/dr + \nu\,\big(d\Phi/dr + (2\overline{v_r^2} - \overline{v_\theta^2} - \overline{v_\varphi^2})/r\big) = 0$ (stated without proof in Bovy, 2026, §5.4.2, Equation (5.45)).
- Prove that, for a system without net rotation, so that $\beta = 1 - (\overline{v_\theta^2} + \overline{v_\varphi^2})/(2\overline{v_r^2})$ and $\sigma_r^2 = \overline{v_r^2}$, this is the Jeans equation of the statement (Bovy, 2026, §5.4.2, Equations (5.46) and (5.47)).
- Prove that substituting $d\Phi/dr = G M(<r)/r^2$ from [Gravitational field and circular velocity of a spherical mass distribution](circular-velocity-of-a-spherical-mass-distribution.md) gives $M(<r) = -(r\sigma_r^2/G)\big(d\ln(\nu\sigma_r^2)/d\ln r + 2\beta\big)$, the mass formula of the statement since $\ln(\nu\sigma_r^2) = \ln\nu + \ln\sigma_r^2$ (Bovy, 2026, §5.4.2, Equation (5.48)).

## Sources

- J. Bovy, *Dynamics and Astrophysics of Galaxies*, open online textbook, [Section 5.4.2](https://galaxiesbook.org/chapters/I-04.-Equilibria-of-Collisionless-Stellar-Systems_4-The-Jeans-equations.html) (the spherical Jeans equation and the anisotropy parameter; the general Jeans equations are in Section 5.4.1).
- Online edition of Bovy (2026), pages for Sections 5.3 and 5.4 read 17 December 2026 (page SHA-256 0aeaab17d4c3f24baa5826ebf81d2d8b4a48910ae5560a81a8571c9dd156f5e9 and 9d70eb541d699582137348025ce8424057ec0528dc11d276d75452c182e7c5b4); the step locators follow its section and equation numbers.
