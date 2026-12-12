# Balbus–Hawley magnetorotational instability

A differentially rotating, electrically conducting fluid threaded by a weak magnetic field is linearly unstable whenever its angular velocity decreases outward, even if it is hydrodynamically stable by the Rayleigh criterion. The maximal growth rate is independent of the field strength and equals the local Oort shear rate.

Setting: ideal incompressible magnetohydrodynamics in cylindrical coordinates $(R,\phi,z)$; equilibrium rotation $\Omega(R)$ with epicyclic frequency $\kappa^2 = 4\Omega^2 + d\Omega^2/d\ln R > 0$; uniform weak vertical field with Alfvén velocity $v_A$ ($v_A^2 = B_0^2/(4\pi\rho)$ in Gaussian units); local axisymmetric perturbations proportional to $e^{i(kz - \omega t)}$ with vertical wavenumber $k$, in the WKB limit $kR \gg 1$.

**Theorem (Velikhov 1959; Chandrasekhar 1960; Balbus–Hawley 1991).** The dispersion relation is

$$
\omega^4 - \left(\kappa^2 + 2k^2v_A^2\right)\omega^2 + k^2v_A^2\left(k^2v_A^2 + \frac{d\Omega^2}{d\ln R}\right) = 0 .
$$

Hence an unstable mode ($\omega^2 < 0$) exists if and only if $d\Omega^2/dR < 0$, and the unstable wavenumbers are exactly those with $k^2v_A^2 < -d\Omega^2/d\ln R$. For Keplerian rotation, $\Omega \propto R^{-3/2}$, the maximal growth rate is

$$
\max_k \sqrt{-\omega^2} = \frac{1}{2}\left|\frac{d\Omega}{d\ln R}\right| = \frac{3}{4}\Omega,
$$

attained at $k^2v_A^2 = \frac{15}{16}\Omega^2$ for every $v_A>0$.

## Depends on

- [Alfvén's frozen-in magnetic flux theorem](../magnetohydrodynamics-and-particle-acceleration/alfven-frozen-in-magnetic-flux.md)

## Proof depends on

- [Alfvén's frozen-in magnetic flux theorem](../magnetohydrodynamics-and-particle-acceleration/alfven-frozen-in-magnetic-flux.md)

## Expansion

1. Write the ideal MHD equations in a rotating cylindrical frame and the equilibrium with $\Omega(R)$ and a uniform vertical field.
2. Linearize for axisymmetric Boussinesq perturbations and use the induction equation for the radial and azimuthal field perturbations.
3. Derive the quartic dispersion relation in $\omega$ and factor it in terms of $\omega^2$.
4. Use the sign of the product of the roots in $\omega^2$ to prove the instability criterion.
5. Optimize the growing root over $k^2 v_A^2$ and evaluate it for Keplerian rotation.

## Sources

- E. P. Velikhov, "Stability of an ideally conducting liquid flowing between cylinders rotating in a magnetic field", Soviet Physics JETP 9 (1959), 995–998; Russian original Zhurnal Eksperimental'noi i Teoreticheskoi Fiziki 36 (1959), 1398–1404.
- S. Chandrasekhar, "The stability of non-dissipative Couette flow in hydromagnetics", Proceedings of the National Academy of Sciences 46 (1960), 253–257, doi:10.1073/pnas.46.2.253.
- S. A. Balbus and J. F. Hawley, "A powerful local shear instability in weakly magnetized disks. I. Linear analysis", The Astrophysical Journal 376 (1991), 214–222, doi:10.1086/170270. Local dispersion relation, criterion and maximal growth rate.
