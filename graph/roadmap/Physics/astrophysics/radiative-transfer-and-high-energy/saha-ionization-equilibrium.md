# Saha ionization equilibrium

In thermal equilibrium the populations of successive ionization stages of an element are fixed by minimizing free energy subject to conservation of nuclei and charge. The result, the Saha equation, expresses the ratio of adjacent stages through the ionization energy, the temperature, the electron density and the internal partition functions.

Setting: an ideal, nonrelativistic, nondegenerate mixture of ions in stages $r$ and $r+1$ of one element and free electrons, in thermal equilibrium at temperature $T$ in a fixed volume; number densities $n_r$, $n_{r+1}$, $n_e$; ionization energy $\chi_r>0$ from the ground state of stage $r$; internal partition functions $U_r(T)$, $U_{r+1}(T)$ made finite by truncating the bound levels; electron spin degeneracy $2$; $k$ and $h$ are the Boltzmann and Planck constants and $m_e$ the electron mass.

**Theorem (Saha 1920).** At equilibrium,

$$
\frac{n_{r+1}\,n_e}{n_r} = \frac{2\,U_{r+1}(T)}{U_r(T)}\left(\frac{2\pi m_e kT}{h^2}\right)^{3/2} e^{-\chi_r/kT}.
$$

For pure hydrogen with ionization fraction $x = n_p/(n_p + n_H)$, total nucleus density $n$, $U_{\mathrm{H}} = 2$ (ground state only) and $U_p = 1$, this reads

$$
\frac{x^2}{1-x} = \frac{1}{n}\left(\frac{2\pi m_e kT}{h^2}\right)^{3/2} e^{-\chi_H/kT},
$$

which has exactly one solution $x \in (0,1)$ for every $n>0$ and $T>0$, and $x$ increases with $T$ at fixed $n$.

## Depends on

None.

## Proof depends on

None.

## Expansion

1. Write the canonical partition function of an ideal gas of particles with internal structure, including translational and internal factors.
2. Compute the chemical potentials $\mu_i = kT\ln\left(n_i\lambda_i^3/g_i\right)$ with thermal wavelength $\lambda_i = h/\sqrt{2\pi m_i kT}$ and internal factors, measuring energies from the ground state of stage $r$.
3. Minimize the Helmholtz free energy under conservation of nuclei and charge to obtain $\mu_r = \mu_{r+1} + \mu_e$.
4. Substitute and cancel the nuclear masses to leading order in $m_e/m_{\rm ion}$ to obtain the Saha equation.
5. Specialize to hydrogen, $U_{\rm H} = 2$ (ground state), $U_p = 1$, and prove existence, uniqueness and monotonicity of the root.

## Sources

- M. N. Saha, "Ionization in the solar chromosphere", Philosophical Magazine, Series 6, 40 (1920), 472–488, doi:10.1080/14786441008636148. Derivation of the ionization equilibrium law.
- G. B. Rybicki and A. P. Lightman, Radiative Processes in Astrophysics, Wiley, New York, 1979, ISBN 0-471-82759-2. Chapter on atomic structure, thermal populations and the Saha equation.
