# Sommerfeld free-electron Fermi sphere and density of states

A three-dimensional non-interacting spin-$1/2$ free-electron gas of density $n > 0$ fills a momentum sphere of radius $k_F = (3\pi^2 n)^{1/3}$, with Fermi energy $E_F = \hbar^2 k_F^2/(2m)$ and density of states $g(E_F) = 3n/(2E_F)$.

Let $\hbar > 0$, electron mass $m > 0$, spin degeneracy $g_s = 2$, and conduction electron number density $n > 0$ in three spatial dimensions with free parabolic dispersion $\varepsilon(\mathbf{k}) = \frac{\hbar^2 |\mathbf{k}|^2}{2m}$. In the thermodynamic limit of periodic box quantization ($\frac{1}{V}\sum_{\mathbf{k},\sigma} \to 2\int \frac{d^3 k}{(2\pi)^3}$):

**1. Fermi wavevector and Fermi energy.** The zero-temperature ground state occupies all wavevectors with $|\mathbf{k}| \le k_F$, where $n = 2\cdot\frac{4\pi k_F^3/3}{(2\pi)^3} = \frac{k_F^3}{3\pi^2}$, fixing the **Fermi wavevector**, **Fermi velocity**, **Fermi energy**, and **Fermi temperature**:

$$
k_F = (3\pi^2 n)^{1/3}, \qquad v_F = \frac{\hbar k_F}{m}, \qquad E_F = \frac{\hbar^2 k_F^2}{2m}, \qquad T_F = \frac{E_F}{k_B}.
$$

**2. Density of states per unit volume.** For $E > 0$, the single-particle density of states per unit volume (including both spin projections) is

$$
g(E) = \frac{1}{2\pi^2}\left(\frac{2m}{\hbar^2}\right)^{3/2}\sqrt{E},
$$

and $g(E) = 0$ for $E \le 0$. Evaluating at $E = E_F$ yields the identity

$$
g(E_F) = \frac{m k_F}{\pi^2\hbar^2} = \frac{3n}{2E_F},
$$

and the ground-state kinetic energy per unit volume is $u_0 = \int_0^{E_F} E\,g(E)\,dE = \frac{3}{5}n E_F$.

## Context

Zero-temperature baseline of the Sommerfeld free-electron model of simple metals, providing the density of states $g(E_F)$ entering electronic heat capacity, Pauli paramagnetism, and Thomas–Fermi screening.

## Depends on

- [Fermi–Dirac occupation of independent modes](../../../quantum-theory-and-statistics/fermi-statistics-and-beta-spectra/fermi-dirac-occupation-of-independent-modes.md)

## Proof depends on

None.

## Expansion

Integrating $2\,(2\pi)^{-3}\,4\pi k^2\,dk$ over $[0, k_F]$ gives $k_F^3/(3\pi^2) = n$. Substituting $k = \sqrt{2mE}/\hbar$ and $dk/dE = m/(\hbar^2 k)$ yields

$$
g(E) = \frac{k^2}{\pi^2}\frac{dk}{dE} = \frac{1}{2\pi^2}\left(\frac{2m}{\hbar^2}\right)^{3/2}\sqrt{E},
$$

and integrating $\int_0^{E_F} E^{3/2}\,dE = \frac{2}{5}E_F^{5/2}$ gives $u_0 = \frac{3}{5}n E_F$.

## Sources

- A. Sommerfeld, "Zur Elektronentheorie der Metalle auf Grund der Fermischen Statistik", *Zeitschrift für Physik* 47, 1–32 (1928), [doi.org](https://doi.org/10.1007/BF01391052).
- N. W. Ashcroft and N. D. Mermin, *Solid State Physics* (Holt, Rinehart and Winston, 1976), Chapter 2, Eqs. (2.21)–(2.64), pp. 35–46.
- C. Kittel, *Introduction to Solid State Physics*, 8th ed. (Wiley, 2005), Chapter 6, pp. 136–142.
