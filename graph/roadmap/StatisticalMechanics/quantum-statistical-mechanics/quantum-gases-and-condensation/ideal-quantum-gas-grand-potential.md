# Grand potential of ideal Bose and Fermi gases in a box

For free non-relativistic bosons or spin-$s$ fermions of mass $m > 0$ in a $d$-dimensional cube $[0, L]^d$, the finite-volume grand potential sums $\pm \beta^{-1} \log(1 \mp e^{-\beta(\varepsilon_k - \mu)})$ over discrete momentum eigenstates.

Let $d \ge 1$, mass $m > 0$, reduced Planck constant $\hbar > 0$, spin degeneracy $g \in \mathbb{N}_{\ge 1}$ ($g = 2s + 1$), and cube side length $L > 0$. Take periodic boundary conditions on $[0, L]^d$, so single-particle wavevectors range over $k \in (2\pi / L) \mathbb{Z}^d$ with kinetic energies

$$
\varepsilon_k = \frac{\hbar^2 \|k\|_2^2}{2m} \ge 0,
$$

each having degeneracy $g$. Fix inverse temperature $\beta > 0$.

1. **Ideal Bose gas grand potential.** For chemical potential $\mu < 0$ (strictly below the $k = 0$ ground state $\varepsilon_0 = 0$), the finite-volume grand potential and pressure are

$$
\Omega_L^{\mathrm{B}}(\beta, \mu) = \frac{g}{\beta} \sum_{k \in (2\pi/L)\mathbb{Z}^d} \log\big(1 - e^{-\beta(\varepsilon_k - \mu)}\big),
\qquad
p_L^{\mathrm{B}}(\beta, \mu) = -\frac{\Omega_L^{\mathrm{B}}(\beta, \mu)}{L^d}.
$$

2. **Ideal Fermi gas grand potential.** For any $\mu \in \mathbb{R}$, the finite-volume grand potential and pressure are

$$
\Omega_L^{\mathrm{F}}(\beta, \mu) = -\frac{g}{\beta} \sum_{k \in (2\pi/L)\mathbb{Z}^d} \log\big(1 + e^{-\beta(\varepsilon_k - \mu)}\big),
\qquad
p_L^{\mathrm{F}}(\beta, \mu) = -\frac{\Omega_L^{\mathrm{F}}(\beta, \mu)}{L^d}.
$$

Both series converge absolutely because $\varepsilon_k \propto \|k\|_2^2$ gives Gaussian decay $e^{-\beta\varepsilon_k}$ as $\|k\|_2 \to \infty$, and the finite-volume mean particle density is

$$
\rho_L^{\mathrm{B/F}}(\beta, \mu) = \partial_\mu p_L^{\mathrm{B/F}}(\beta, \mu) = \frac{g}{L^d} \sum_{k \in (2\pi/L)\mathbb{Z}^d} \frac{1}{e^{\beta(\varepsilon_k - \mu)} \mp 1}.
$$

## Depends on

- [Bose–Einstein occupation of independent modes](bose-einstein-occupation-of-independent-modes.md): finite-mode Bose–Einstein grand partition function
- [Fermi–Dirac occupation of independent modes](../../../Physics/quantum-theory-and-statistics/fermi-statistics-and-beta-spectra/fermi-dirac-occupation-of-independent-modes.md): finite-mode Fermi–Dirac grand partition function

## Proof depends on

- [Bose–Einstein occupation of independent modes](bose-einstein-occupation-of-independent-modes.md): mode factorization of the bosonic grand partition function
- [Fermi–Dirac occupation of independent modes](../../../Physics/quantum-theory-and-statistics/fermi-statistics-and-beta-spectra/fermi-dirac-occupation-of-independent-modes.md): mode factorization of the fermionic grand partition function

## Background

- [Particle-in-a-box energy levels](../../../Physics/quantum-mechanics/particle-in-a-box-and-one-dimensional-models/box-energy.md): Dirichlet box spectrum counterpart for a free quantum particle

## Sources

- K. Huang, *Statistical Mechanics*, 2nd ed., Wiley, 1987, Chapter 9, §9.4 and Chapter 12, §12.3, [ISBN 978-0-471-81518-1](https://www.wiley.com/en-us/Statistical+Mechanics%2C+2nd+Edition-p-9780471815181).
- O. Bratteli and D. W. Robinson, *Operator Algebras and Quantum Statistical Mechanics 2*, 2nd ed., Springer, 1997, §5.2.5, [doi:10.1007/978-3-662-03444-6](https://doi.org/10.1007/978-3-662-03444-6).
