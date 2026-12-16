# Tolman surface brightness dimming theorem

The bolometric surface brightness of a source observed through any spacetime falls as $(1+z)^{-4}$, independently of distance, spatial curvature or expansion history; equivalently $I_\nu/\nu^3$ is constant along every light ray.

Setting: as in Etherington's theorem, with $(M,g)$ time-oriented, geometric optics, and no absorption, emission or scattering between source and observer. Photons are described by a distribution function $f$ on the future null mass shell, constant along the geodesic spray. The specific intensity measured by an observer with four-velocity $u$ at frequency $\nu = -g(u,k)/h$ is $I_\nu = (h^4\nu^3/c^2)\, f$ with $f$ the photon number per unit $d^3x\, d^3p$, and the bolometric surface brightness is $\mathcal{B} = \int_0^\infty I_\nu\, d\nu$, the power received per unit area per unit solid angle.

**Theorem (Tolman 1930).** Along every null geodesic from source to observer, $I_\nu/\nu^3$ is constant. Hence an extended source with rest-frame specific intensity $I^S_{\nu}$ is observed with

$$
I^O_{\nu_O} = \frac{I^S_{(1+z)\nu_O}}{(1+z)^3}, \qquad \mathcal{B}_O = \frac{\mathcal{B}_S}{(1+z)^4}.
$$

The bolometric law also follows from distance duality: for an isotropic source of luminosity $L$ and proper area $A$, $\mathcal{B}_O = \mathcal{F}/\Delta\Omega_O = \big(L/4\pi d_L^2\big)\big(d_A^2/A\big) = \mathcal{B}_S(1+z)^{-4}$.

## Depends on

- [Etherington's distance-duality (reciprocity) theorem](etherington-distance-duality-theorem.md)
- [Liouville's theorem for Hamiltonian flows](../../classical-mechanics/hamiltonian-and-lagrangian-mechanics/liouville-theorem-for-hamiltonian-flows.md)

## Proof depends on

- [Etherington's distance-duality (reciprocity) theorem](etherington-distance-duality-theorem.md)
- [Liouville's theorem for Hamiltonian flows](../../classical-mechanics/hamiltonian-and-lagrangian-mechanics/liouville-theorem-for-hamiltonian-flows.md)

## Expansion

1. Define the photon distribution on the null mass shell and the relation $I_\nu = h^4\nu^3 f/c^2$ between specific intensity and phase-space density.
2. Prove that the invariant phase-space volume element is preserved by the geodesic spray (Liouville), so $f$ is constant along rays in the absence of collisions.
3. Deduce that $I_\nu/\nu^3$ is invariant and frame-independent, using $\nu_S = (1+z)\nu_O$.
4. Integrate over frequency to obtain the $(1+z)^{-4}$ law for $\mathcal{B}$.
5. Give the alternative derivation from $d_L = (1+z)^2 d_A$.

## Sources

- R. C. Tolman, "On the estimation of distances in a curved universe with a non-static line element", Proceedings of the National Academy of Sciences 16 (1930), 511–520. DOI: 10.1073/pnas.16.7.511. Surface-brightness law.
- G. F. R. Ellis, R. Maartens and M. A. H. MacCallum, Relativistic Cosmology, Cambridge University Press, 2012. ISBN 978-0-521-38115-4. Kinetic-theory derivation and relation to reciprocity.
