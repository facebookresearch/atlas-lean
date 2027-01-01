# Toomre's Q > 1 local axisymmetric disk stability criterion

A thin, differentially rotating, self-gravitating disk is stable against tightly wound axisymmetric perturbations exactly when random motions and rotational shear together overcome self-gravity at every wavelength. The condition is expressed by a single dimensionless number $Q$, which must exceed $1$.

Setting: Consider a razor-thin disk with surface density $\Sigma$ and epicyclic frequency $\kappa$, and axisymmetric perturbations proportional to $e^{i(kR-\omega t)}$ in the tight-winding (WKB) approximation $|kR|\gg1$. For a fluid disk let $c_s$ be the sound speed; for a stellar disk let the radial velocity distribution be Gaussian with dispersion $\sigma_R$ and define the reduction factor

$$
\mathcal F(s,\chi)=\frac{1-s^2}{\sin\pi s}\int_0^\pi e^{-\chi(1+\cos\tau)}\sin(s\tau)\sin\tau\,d\tau,\qquad s=\frac{\omega}{\kappa},\quad \chi=\frac{k^2\sigma_R^2}{\kappa^2},
$$

whose limit at $s\to0$ is $\mathcal F(0,\chi)=\left(1-e^{-\chi}I_0(\chi)\right)/\chi$.

**Fluid and stellar stability criteria (Binney–Tremaine §6.2; Toomre 1964 for the stellar case).**

1. Fluid disk: the dispersion relation is $\omega^2=\kappa^2-2\pi G\Sigma|k|+c_s^2k^2$, and $\omega^2>0$ for every $k\neq0$ if and only if $Q_{\mathrm{gas}}=c_s\kappa/(\pi G\Sigma)>1$; at $Q_{\mathrm{gas}}=1$ the disk is marginally stable at $|k|=\pi G\Sigma/c_s^2$.
2. Stellar disk: the dispersion relation is $\omega^2=\kappa^2-2\pi G\Sigma|k|\,\mathcal F(\omega/\kappa,\chi)$, and the disk is stable against all axisymmetric tightly wound perturbations if and only if

    $$
    Q_{\mathrm{star}}=\frac{\sigma_R\kappa}{\beta\,G\Sigma}>1.
    $$

Here $\beta=2\pi\max_{\chi>0}\left(1-e^{-\chi}I_0(\chi)\right)/\sqrt\chi=3.3582\ldots$, which is usually rounded to $3.36$.

## Depends on

- [Jeans instability of a uniform medium](jeans-instability-of-a-uniform-medium.md)
- [Circular velocity of a spherical mass distribution](circular-velocity-of-a-spherical-mass-distribution.md)

## Proof depends on

- [Jeans instability of a uniform medium](jeans-instability-of-a-uniform-medium.md)

## Expansion

1. Define the epicyclic frequency $\kappa^2=R\,d\Omega^2/dR+4\Omega^2$ for a disk in circular rotation.
2. Solve Poisson's equation for a tightly wound surface-density wave to obtain the potential perturbation $\Phi_1=-2\pi G\Sigma_1/|k|$.
3. Linearize the fluid equations in the rotating disk and derive the fluid dispersion relation; minimize $\omega^2$ over $k$ to obtain $Q_{\mathrm{gas}}>1$.
4. Linearize the collisionless Boltzmann equation along epicyclic orbits with a Schwarzschild distribution to derive the reduction factor and the stellar dispersion relation.
5. At marginal stability $\omega=0$, maximize $2\pi G\Sigma|k|\mathcal F(0,\chi)/\kappa^2$ over $k$, giving the constant $\beta$.

## Sources

- A. Toomre, "On the gravitational stability of a disk of stars," The Astrophysical Journal 139 (1964), 1217–1238. DOI: 10.1086/147861.
- J. Binney and S. Tremaine, Galactic Dynamics, 2nd edition, Princeton University Press, 2008. ISBN 978-0-691-13027-9. Section 6.2 "Wave mechanics of differentially rotating disks" (dispersion relations for fluid and stellar disks and local stability of differentially rotating disks) and Appendix K "Derivation of the reduction factor".
