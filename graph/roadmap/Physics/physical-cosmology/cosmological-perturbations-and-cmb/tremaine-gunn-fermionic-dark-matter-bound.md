# Tremaine–Gunn phase-space bound on fermionic dark matter

Collisionless evolution cannot raise the coarse-grained phase-space density of dark matter above the maximum of its primordial fine-grained density; for fermions that decoupled while relativistic this maximum is $g/(2h^3)$, which gives a lower bound on the fermion mass from the core density and velocity dispersion of dark halos.

Setting: a species of neutral fermions of mass $m$ with $g$ internal states decouples from thermal equilibrium at zero chemical potential while relativistic, with fine-grained phase-space number density $f(\boldsymbol x,\boldsymbol p) = \frac{g}{h^3}\big(e^{|\boldsymbol p|c/k_B T} + 1\big)^{-1}$, so $\sup f = g/(2h^3)$. Afterwards the particles are collisionless: $f$ is transported by a Hamiltonian (geodesic or Vlasov–Poisson) flow, and the redshift of momenta in an expanding background preserves this form with $T \propto 1/a$. For a measurable phase-space region $D$ of finite positive volume $|D|$, the coarse-grained density is $\bar f_D(t) = |D|^{-1}\int_D f(t)\, d^3x\, d^3p$. A halo core has central mass density $\rho_0$ and one-dimensional velocity dispersion $\sigma$; for an isothermal core, $r_c$ is the King radius, $\rho_0 = 9\sigma^2/(4\pi G r_c^2)$.

**Theorem (Tremaine–Gunn 1979).** (i) For all later times $t$ and all regions $D$, $\bar f_D(t) \le g/(2h^3)$. (ii) If the coarse-grained distribution at the centre of a halo made of these fermions is Maxwellian with density $\rho_0$ and dispersion $\sigma$, then

$$
\frac{\rho_0}{m^4(2\pi\sigma^2)^{3/2}} \le \frac{g}{2h^3}, \qquad \text{so for an isothermal core} \qquad m^4 \ge \frac{9h^3}{(2\pi)^{5/2}\, g\, G\,\sigma\, r_c^2}.
$$

(iii) Independently of the production history, the Pauli principle gives the weaker bound with $g/(2h^3)$ replaced by $g/h^3$.

## Depends on

- [Liouville's theorem for Hamiltonian flows](../../classical-mechanics/hamiltonian-and-lagrangian-mechanics/liouville-theorem-for-hamiltonian-flows.md)
- [Newtonian derivation of the Friedmann equation](../expanding-universe/newtonian-derivation-of-the-friedmann-equation.md)

## Proof depends on

- [Liouville's theorem for Hamiltonian flows](../../classical-mechanics/hamiltonian-and-lagrangian-mechanics/liouville-theorem-for-hamiltonian-flows.md)

## Expansion

1. Prove that the free-streaming relativistic Fermi–Dirac distribution keeps its form under cosmological momentum redshift, so its supremum stays $g/(2h^3)$.
2. Apply Liouville's theorem: $f$ is constant along the volume-preserving flow, hence $\sup f(t) = \sup f(0)$.
3. Bound averages by suprema: $\bar f_D(t) \le \sup f(t)$.
4. Compute the maximum phase-space density of a Maxwellian, $n_0/\big(m^3(2\pi\sigma^2)^{3/2}\big)$ with $n_0 = \rho_0/m$.
5. Insert the King-radius relation and solve for $m$.

## Sources

- S. Tremaine and J. E. Gunn, "Dynamical role of light neutral leptons in cosmology", Physical Review Letters 42 (1979), 407–410. DOI: 10.1103/PhysRevLett.42.407. Phase-space bound.
