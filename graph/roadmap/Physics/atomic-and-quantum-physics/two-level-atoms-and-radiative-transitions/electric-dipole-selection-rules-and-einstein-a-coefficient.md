# Hydrogenic electric-dipole selection rules and Einstein $A$-coefficient

For one-electron atomic eigenstates $|n, l, m, m_s\rangle$, electric-dipole matrix elements of $\mathbf{d} = -e\mathbf{r}$ vanish unless $\Delta l = \pm 1$, $\Delta m \in \{0, \pm 1\}$, and $\Delta m_s = 0$, and summing Fermi's golden rule over vacuum photon modes gives the spontaneous emission rate $A_{21} \propto \omega_{21}^3 |\mathbf{d}_{12}|^2$.

**Theorem.** Consider a nonrelativistic one-electron central-field atom with orthonormal energy eigenstates $|n, l, m, m_s\rangle = R_{nl}(r)Y_l^m(\theta, \varphi)\chi_{m_s}$ ($l \in \mathbb{N}$, $|m| \le l$, $m_s \in \{\pm\frac{1}{2}\}$) and electric-dipole operator $\mathbf{d} = -e\mathbf{r}$ ($e > 0$).

**1. Electric-dipole (E1) selection rules.** The spherical components $d_q = -e\sqrt{4\pi/3}\,r Y_1^q(\theta, \varphi)$ ($q \in \{-1, 0, +1\}$) form an irreducible rank-$1$ spherical tensor operator with odd parity ($\Pi\mathbf{d}\Pi = -\mathbf{d}$) acting trivially on spin. Consequently, the transition matrix element $\langle n', l', m', m_s' | d_q | n, l, m, m_s \rangle$ vanishes unless all three selection rules hold simultaneously:

$$
\Delta l = l' - l = \pm 1, \qquad \Delta m = m' - m = q \in \{-1, 0, +1\}, \qquad \Delta m_s = m_s' - m_s = 0.
$$

(The case $\Delta l = 0$ is excluded by parity $(-1)^{l'} = -(-1)^l$ despite being permitted by the rank-$1$ angular-momentum triangle inequality $|l' - l| \le 1 \le l' + l$.)

**2. Einstein $A$-coefficient of spontaneous emission.** For an E1-allowed transition from upper state $|2\rangle$ to lower state $|1\rangle$ with Bohr frequency $\omega_{21} = (E_2 - E_1)/\hbar > 0$ and transition dipole vector $\mathbf{d}_{12} = \langle 1|\mathbf{d}|2\rangle$, coupling to the quantized electromagnetic field vacuum in the dipole approximation ($\omega_{21} a_0 / c \ll 1$) and summing Fermi's golden rule over all photon wavevectors $\mathbf{k}$ and both transverse polarizations yields the spontaneous decay rate

$$
A_{21} = \frac{\omega_{21}^3\,|\mathbf{d}_{12}|^2}{3\pi\varepsilon_0\hbar c^3}.
$$

## Context

Combines angular-momentum tensor selection rules (Wigner–Eckart and parity) with Fermi's golden rule to determine allowed atomic optical lines and their radiative lifetimes $\tau = A_{21}^{-1}$.

## Depends on

- [Fermi's golden rule for harmonic perturbations into a continuum](fermis-golden-rule-for-harmonic-perturbations.md)
- [Einstein coefficients from detailed balance](../../thermodynamics-and-heat-transfer/kinetic-theory-fluctuations-and-transport/einstein-coefficients-and-detailed-balance.md)

## Proof depends on

- [Fermi's golden rule for harmonic perturbations into a continuum](fermis-golden-rule-for-harmonic-perturbations.md)
- [Einstein coefficients from detailed balance](../../thermodynamics-and-heat-transfer/kinetic-theory-fluctuations-and-transport/einstein-coefficients-and-detailed-balance.md)

## Expansion

Spin independence forces $\langle m_s'|m_s\rangle = \delta_{m_s', m_s}$. Azimuthal integration $\int_0^{2\pi} e^{i(m + q - m')\varphi}\,d\varphi$ forces $m' = m + q$. The rank-$1$ Wigner–Eckart triangle rule limits $l' \in \{l-1, l, l+1\}$, while odd parity of $\mathbf{r}$ requires $(-1)^{l'+l+1} = 1$, eliminating $l' = l$ and leaving $\Delta l = \pm 1$. For $A_{21}$, insert the single-photon vacuum electric field $\sqrt{\hbar\omega/(2\varepsilon_0 V)}$ and free-space photon density of states $\frac{V\omega^2}{\pi^2 c^3}$ (two polarizations) into Fermi's golden rule and average $|\hat{\boldsymbol{\epsilon}}\cdot\mathbf{d}_{12}|^2$ over angles and polarizations (factor $1/3$ per polarization, $2/3$ summed) to obtain $\frac{\omega_{21}^3|\mathbf{d}_{12}|^2}{3\pi\varepsilon_0\hbar c^3}$.

## Sources

- C. J. Foot, *Atomic Physics* (Oxford University Press, 2005), Section 2.2 (selection rules and parity) and Sections 1.7 and 7.6, [Oxford Academic](https://global.oup.com/academic/product/atomic-physics-9780198506966).
- J. J. Sakurai and J. Napolitano, *Modern Quantum Mechanics*, 3rd ed. (Cambridge University Press, 2020), Sections 3.11 and 5.8, [doi.org](https://doi.org/10.1017/9781108587280).
- R. Loudon, *The Quantum Theory of Light*, 3rd ed. (Oxford University Press, 2000), Section 4.10.
