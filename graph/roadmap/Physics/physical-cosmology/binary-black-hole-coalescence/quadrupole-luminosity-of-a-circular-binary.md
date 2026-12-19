# Quadrupole luminosity of a circular binary

Two point masses on a circular Newtonian orbit radiate gravitational waves at twice the orbital frequency. By the quadrupole formula their luminosity is $\tfrac{32}{5}\, G^4 \mu^2 M^3/(c^5 a^5)$, and they lose angular momentum at the rate $L/\Omega$.

Let $G, c > 0$, $m_1, m_2 > 0$, $M = m_1 + m_2$, $\mu = m_1 m_2/M$, and let the [chirp mass](chirp-mass-of-a-binary.md) be $\mathcal{M}$. Consider the relative orbit $x(t) = a(\cos\Omega t, \sin\Omega t, 0)$ with separation $a > 0$ and Kepler frequency $\Omega = \sqrt{GM/a^3}$, and its mass quadrupole $I_{ij}(t) = \mu\, x_i(t) x_j(t)$, with trace-free part $I^{\mathrm{TF}}_{ij} = I_{ij} - \tfrac13 \delta_{ij} I_{kk}$. Assume the quadrupole formulas of linearized gravity for a slowly moving, weakly gravitating source: the luminosity $L$ and the orbit-averaged rate of change of the orbital angular momentum $\vec J$ are

$$
L = \frac{G}{5c^5} \Big\langle \dddot{I}^{\mathrm{TF}}_{ij}\, \dddot{I}^{\mathrm{TF}}_{ij} \Big\rangle, \qquad \Big\langle \frac{dJ_i}{dt} \Big\rangle = -\frac{2G}{5c^5}\, \epsilon_{ijk} \Big\langle \ddot{I}^{\mathrm{TF}}_{jl}\, \dddot{I}^{\mathrm{TF}}_{kl} \Big\rangle ,
$$

where $\langle\cdot\rangle$ is the average over an orbital period and $\epsilon_{123} = 1$. These are the Einstein quadrupole formula and the quadrupole angular-momentum flux with the averaged balance equations, in the form of Blanchet, Eqs. (4), (5) and (9): the radiation carries away angular momentum at the rate $\tfrac{2G}{5c^5}\epsilon_{ijk}\langle \ddot{I}^{\mathrm{TF}}_{jl}\dddot{I}^{\mathrm{TF}}_{kl}\rangle$, and the orbit loses it at that rate. Then:

1. $I^{\mathrm{TF}}_{ij}(t)$ is a constant plus a term oscillating at angular frequency $2\Omega$ only, so the waves have angular frequency $\omega_{\mathrm{gw}} = 2\Omega$.
2. The luminosity is

    $$
    L = \frac{32}{5} \frac{G^4 \mu^2 M^3}{c^5 a^5} = \frac{32}{5} \frac{c^5}{G} \Big(\frac{G \mathcal{M}\, \Omega}{c^3}\Big)^{10/3} .
    $$

3. The orbit-averaged loss of angular momentum is along the orbital axis, opposite to $\vec J$, at the rate $|\langle d\vec J/dt\rangle| = L/\Omega$.

## Depends on

- [Chirp mass of a binary](chirp-mass-of-a-binary.md): the mass combination in the second form of the luminosity
- [Plane gravitational waves in linearized gravity](../plane-gravitational-waves-in-linearized-gravity.md): the linearized theory whose quadrupole formula is assumed
- [Newtonian trace-free mass quadrupole](newtonian-trace-free-mass-quadrupole.md)
- [Far-zone waveform of a Newtonian mass quadrupole](far-zone-newtonian-quadrupole-waveform.md)
- [Einstein quadrupole luminosity formula](einstein-quadrupole-luminosity-formula.md)
- [Orbit-averaged quadrupole angular-momentum balance](orbit-averaged-quadrupole-angular-momentum-balance.md)

## Proof depends on

- [Chirp mass of a binary](chirp-mass-of-a-binary.md): the identity $\mathcal{M}^{10/3} = \mu^2 M^{4/3}$
- [Far-zone waveform of a Newtonian mass quadrupole](far-zone-newtonian-quadrupole-waveform.md): connects the time-dependent quadrupole to the radiative harmonic
- [Einstein quadrupole luminosity formula](einstein-quadrupole-luminosity-formula.md): supplies the power law before specialization to circular motion
- [Orbit-averaged quadrupole angular-momentum balance](orbit-averaged-quadrupole-angular-momentum-balance.md): supplies the sign and normalization of the orbital loss

## Expansion


The [Newtonian trace-free mass quadrupole](newtonian-trace-free-mass-quadrupole.md) identifies the source moment, and the [far-zone waveform](far-zone-newtonian-quadrupole-waveform.md) connects its oscillation at $2\Omega$ to the radiation. The circular-orbit calculation evaluates the contractions in the [luminosity formula](einstein-quadrupole-luminosity-formula.md) and the [angular-momentum balance law](orbit-averaged-quadrupole-angular-momentum-balance.md), then uses Kepler’s law and the [chirp-mass identity](chirp-mass-rpow-ten-thirds.md) to rewrite the power. The upstream derivations remain: the retarded Lorenz-gauge solution, the slow-motion reduction of its source integral before transverse-traceless projection, and the derivation of the flux laws, including the luminosity integral from the averaged gravitational-wave stress–energy.

## Sources

- P. C. Peters and J. Mathews, "Gravitational Radiation from Point Masses in a Keplerian Orbit", *Physical Review* 131 (1963), 435–440. [doi:10.1103/PhysRev.131.435](https://doi.org/10.1103/PhysRev.131.435)
- P. C. Peters, "Gravitational Radiation and the Motion of Two Point Masses", *Physical Review* 136 (1964), B1224–B1232. [doi:10.1103/PhysRev.136.B1224](https://doi.org/10.1103/PhysRev.136.B1224)
- R. A. Isaacson, "Gravitational Radiation in the Limit of High Frequency. I. The Linear Approximation and Geometrical Optics", *Physical Review* 166 (1968), 1263–1271. [doi:10.1103/PhysRev.166.1263](https://doi.org/10.1103/PhysRev.166.1263)
- K. S. Thorne, "Multipole expansions of gravitational radiation", *Reviews of Modern Physics* 52 (1980), 299–339. [doi:10.1103/RevModPhys.52.299](https://doi.org/10.1103/RevModPhys.52.299)
- L. Blanchet, "Gravitational Radiation from Post-Newtonian Sources and Inspiralling Compact Binaries", *Living Reviews in Relativity* 17 (2014), 2. [doi:10.12942/lrr-2014-2](https://doi.org/10.12942/lrr-2014-2); [arXiv:1310.1528v2](https://arxiv.org/abs/1310.1528v2), §1.2, Eqs. (3)–(5) and (9), pp. 9–10 (the trace-free quadrupole moment, the energy flux, the signed angular-momentum flux $\mathcal G_i = \tfrac{G}{c^5}\tfrac25\epsilon_{iab}\,\ddot Q_{ac}\dddot Q_{bc}$ with $\epsilon_{123} = 1$, and the balance equations $\langle dE/dt\rangle = -\langle\mathcal F\rangle$, $\langle dJ_i/dt\rangle = -\langle\mathcal G_i\rangle$).
