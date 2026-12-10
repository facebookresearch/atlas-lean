# Debye lattice heat capacity and low-temperature $T^3$ law

The three-dimensional Debye model yields a closed integral formula for the lattice heat capacity $C_V(T)$, recovering the classical Dulong–Petit limit $3Nk_B$ as $T \to \infty$ and the exact cubic law $\frac{12\pi^4}{5}N k_B (T/\Theta_D)^3$ as $T \to 0^+$.

**Theorem.** Let $N \ge 1$, $k_B > 0$, and $\Theta_D > 0$ in the three-dimensional Debye phonon model with internal energy $U_D(T)$ for $T > 0$.

**1. Exact Debye heat-capacity integral.** Differentiating $U_D(T)$ under the integral sign with respect to $T$ and substituting $x = \hbar\omega/(k_B T)$ gives, for every $T > 0$,

$$
C_V(T) = \frac{d U_D}{dT} = 9 N k_B \left(\frac{T}{\Theta_D}\right)^3 \int_0^{\Theta_D/T} \frac{x^4 e^x}{(e^x - 1)^2}\,dx.
$$

In particular, $C_V(T) > 0$ and $C_V$ is strictly increasing on $(0, \infty)$.

**2. High-temperature Dulong–Petit limit ($T \to \infty$).** As $T/\Theta_D \to \infty$, the upper limit $x_D = \Theta_D/T \to 0^+$ and $\frac{x^4 e^x}{(e^x - 1)^2} = x^2 - \frac{x^4}{12} + O(x^6)$, giving

$$
\lim_{T \to \infty} C_V(T) = 3 N k_B, \qquad C_V(T) = 3 N k_B \left(1 - \frac{1}{20}\left(\frac{\Theta_D}{T}\right)^2 + O\!\left(\left(\frac{\Theta_D}{T}\right)^4\right)\right).
$$

**3. Low-temperature Debye $T^3$ law ($T \to 0^+$).** Using the exact evaluation

$$
\int_0^\infty \frac{x^4 e^x}{(e^x - 1)^2}\,dx = 4\Gamma(4)\zeta(4) = \frac{4\pi^4}{15}
$$

together with the exponential tail bound on $[x_D, \infty)$, as $T/\Theta_D \to 0^+$,

$$
C_V(T) = \frac{12\pi^4}{5} N k_B \left(\frac{T}{\Theta_D}\right)^3 + O\!\left(N k_B \left(\frac{\Theta_D}{T}\right) e^{-\Theta_D/T}\right).
$$

## Context

Explains the experimentally observed $T^3$ low-temperature lattice specific heat of insulating crystals, in contrast to the exponentially suppressed $e^{-\Theta_E/T}$ behavior of the Einstein single-frequency model.

## Depends on

- [Debye acoustic-continuum phonon model and cutoff frequency](debye-phonon-model-and-cutoff-frequency.md)

## Proof depends on

- [Debye acoustic-continuum phonon model and cutoff frequency](debye-phonon-model-and-cutoff-frequency.md)
- [Einstein Heat Capacity](../../../Chemistry/chemical-thermodynamics/quantum-statistics-and-fluctuations/einstein-heat-capacity.md)

## Expansion

Differentiate $\frac{\hbar\omega}{e^{\hbar\omega/(k_B T)} - 1}$ with respect to $T$ (dominated convergence applies on $[0, \omega_D]$ for every $T > 0$) and set $x = \hbar\omega/(k_B T)$ to obtain the Debye integral. For $T \to \infty$, integrate $x^2 - x^4/12 + O(x^6)$ over $[0, x_D]$ to get $\frac{1}{3}x_D^3 - \frac{1}{60}x_D^5 + O(x_D^7)$ and multiply by $9Nk_B x_D^{-3}$. For $T \to 0^+$, integrate by parts:

$$
\int_0^\infty \frac{x^4 e^x}{(e^x - 1)^2}\,dx = 4\int_0^\infty \frac{x^3}{e^x - 1}\,dx = 4\sum_{n=1}^\infty \frac{6}{n^4} = 24\zeta(4) = \frac{4\pi^4}{15},
$$

and multiplying by $9$ gives $\frac{12\pi^4}{5}$.

## Sources

- P. Debye, "Zur Theorie der spezifischen Wärmen", *Annalen der Physik* 344 (39), 789–839 (1912), [doi.org](https://doi.org/10.1002/andp.19123441404).
- N. W. Ashcroft and N. D. Mermin, *Solid State Physics* (Holt, Rinehart and Winston, 1976), Chapter 23, Eqs. (23.26)–(23.31), pp. 459–461.
- C. Kittel, *Introduction to Solid State Physics*, 8th ed. (Wiley, 2005), Chapter 5, Eqs. (26)–(30), pp. 115–116.
