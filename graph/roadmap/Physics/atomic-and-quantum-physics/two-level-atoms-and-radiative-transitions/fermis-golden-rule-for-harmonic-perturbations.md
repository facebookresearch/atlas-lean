# Fermi's golden rule for harmonic perturbations into a continuum

Under first-order time-dependent perturbation theory for a harmonic perturbation $V e^{-i\omega t} + V^\dagger e^{i\omega t}$ switched on at $t = 0$, the total transition probability into a continuum of final states with density of states $\rho(E)$ grows asymptotically at the constant Fermi golden-rule rate $\Gamma_{i\to f} = \frac{2\pi}{\hbar}|V_{fi}|^2\rho(E_i + \hbar\omega)$.

**Theorem (Fermi's golden rule).** Let $\hbar > 0$, initial eigenstate energy $E_i \in \mathbb{R}$, and driving angular frequency $\omega > 0$. Consider a continuum (or quasi-continuum) of unperturbed final eigenstates parametrized by energy $E \in \mathbb{R}$ with nonnegative density of states $\rho(E)$ and coupling matrix element $V(E) = \langle E | V | i \rangle$ for a harmonic perturbation $H'(t) = V e^{-i\omega t} + V^\dagger e^{i\omega t}$ switched on at $t = 0$. In first-order time-dependent perturbation theory (keeping the absorption term $e^{-i\omega t}$ near $E_f = E_i + \hbar\omega$), the first-order transition probability into states in $[E, E + dE]$ at time $t > 0$ is

$$
dP^{(1)}(E, t) = \frac{|V(E)|^2}{\hbar^2}\,\left|\int_0^t e^{i(E - E_i - \hbar\omega)s/\hbar}\,ds\right|^2 \rho(E)\,dE.
$$

Assume $g(E) := |V(E)|^2 \rho(E)$ belongs to $L^1(\mathbb{R})$ and is continuous at the resonant final energy $E_f = E_i + \hbar\omega$. Then the long-time transition rate $\Gamma_{i \to f} = \lim_{t \to \infty} P^{(1)}(t)/t$ exists and equals

$$
\Gamma_{i \to f} = \frac{2\pi}{\hbar}\,\big|V(E_i + \hbar\omega)\big|^2\,\rho(E_i + \hbar\omega).
$$

(For a time-independent Hermitian perturbation $H'(t) = W$ switched on at $t = 0$, the same limit yields the elastic transition rate $\Gamma_{i\to f} = \frac{2\pi}{\hbar}|W(E_i)|^2\rho(E_i)$; for stimulated emission driven by $V^\dagger e^{i\omega t}$, the resonant energy is $E_i - \hbar\omega$.)

## Context

Connects the pure-analysis squared-sinc Fejér kernel limit directly to the physical transition-rate law of quantum mechanics and atomic spectroscopy. Physical validity requires times $t$ large compared to the inverse bandwidth of $g$ yet short enough that initial-state depletion remains negligible ($\Gamma_{i\to f} t \ll 1$).

## Depends on

- [Long-time limit of the first-order transition probability](../../quantum-mechanics/postulates-of-finite-dimensional-quantum-mechani/quantum-dynamics-and-matter/two-state-systems/long-time-limit-of-the-first-order-transition-probability.md)

## Proof depends on

- [Long-time limit of the first-order transition probability](../../quantum-mechanics/postulates-of-finite-dimensional-quantum-mechani/quantum-dynamics-and-matter/two-state-systems/long-time-limit-of-the-first-order-transition-probability.md)

## Expansion

Change integration variables from energy $E$ to Bohr transition frequency $\omega_E = (E - E_i)/\hbar$ ($dE = \hbar\,d\omega_E$). Then $P^{(1)}(t)/t$ becomes $\hbar^{-1}$ times the Fejér-kernel average of $g(E_i + \hbar\omega_E)$ against $F_t(\omega_E - \omega) = |\int_0^t e^{ixs}\,ds|^2$. Applying the long-time limit theorem for $F_t$ immediately yields $\frac{2\pi}{\hbar}g(E_i + \hbar\omega)$.

## Sources

- P. A. M. Dirac, "The Quantum Theory of the Emission and Absorption of Radiation", *Proceedings of the Royal Society of London A* 114, 243–265 (1927), [doi.org](https://doi.org/10.1098/rspa.1927.0039).
- J. J. Sakurai and J. Napolitano, *Modern Quantum Mechanics*, 3rd ed. (Cambridge University Press, 2020), Section 5.7, Eq. (5.264), [doi.org](https://doi.org/10.1017/9781108587280).
- R. P. Feynman, R. B. Leighton and M. Sands, *The Feynman Lectures on Physics*, Vol. III (Basic Books, 2010), Section 9-6, [official online edition](https://www.feynmanlectures.caltech.edu/III_09.html#Ch9-S6).
