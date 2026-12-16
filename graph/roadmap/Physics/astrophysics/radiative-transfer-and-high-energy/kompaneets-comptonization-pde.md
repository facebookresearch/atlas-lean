# Kompaneets Comptonization equation and Bose–Einstein equilibrium

Repeated Compton scattering of photons by a thermal bath of nonrelativistic electrons is described, to leading order in the electron temperature and photon energy, by a nonlinear Fokker–Planck equation in photon energy. The equation conserves photon number, has a free-energy Lyapunov functional, and its zero-flux stationary states are exactly the Bose–Einstein distributions.

Setting: a spatially homogeneous, isotropic photon gas with occupation number $n(x,t) \ge 0$, where $x = h\nu/kT_e$; electrons with number density $n_e$ and temperature $T_e$, $kT_e \ll m_ec^2$ and $h\nu \ll m_ec^2$; scattering in the Thomson limit with cross section $\sigma_T$; Compton parameter $y$ with $dy = \frac{kT_e}{m_ec^2}\,n_e\sigma_T c\,dt$.

**Theorem (Kompaneets 1956).** To leading order in $kT_e/m_ec^2$ and $h\nu/m_ec^2$, the kinetic equation for Compton scattering reduces to

$$
\frac{\partial n}{\partial y} = \frac{1}{x^2}\frac{\partial}{\partial x}\left[x^4\left(\frac{\partial n}{\partial x} + n + n^2\right)\right].
$$

For solutions whose flux $x^4(\partial_x n + n + n^2)$ vanishes at $x = 0$ and $x = \infty$, the photon number $\int_0^\infty x^2 n\,dx$ is conserved and

$$
\mathcal{F}[n] = \int_0^\infty x^2\left[n\ln n - (1+n)\ln(1+n) + xn\right]dx
$$

satisfies

$$
\frac{d\mathcal{F}}{dy} = -\int_0^\infty \frac{x^4\left(\partial_x n + n + n^2\right)^2}{n(1+n)}\,dx \le 0 .
$$

The positive stationary solutions with zero flux are exactly $n(x) = (e^{x+\mu} - 1)^{-1}$ with $\mu \ge 0$.

## Depends on

- [Klein–Nishina differential cross section](../../quantum-field-theory/quantum-electrodynamics/klein-nishina-differential-cross-section.md)

## Proof depends on

- [Klein–Nishina differential cross section](../../quantum-field-theory/quantum-electrodynamics/klein-nishina-differential-cross-section.md)

## Expansion

1. Write the Boltzmann collision integral for photon–electron scattering with stimulated emission factors $(1+n)$ and a Maxwellian electron distribution.
2. Take the Thomson limit of the Klein–Nishina cross section and expand the collision integral in the small energy transfer to second order (Fokker–Planck expansion).
3. Use detailed balance with respect to the Planck and Bose–Einstein distributions to fix the drift term, obtaining the Kompaneets equation.
4. Prove number conservation by integrating the divergence form against $x^2$.
5. Compute $d\mathcal{F}/dy$ by integration by parts using $\partial_x\left(\ln\frac{n}{1+n} + x\right) = \frac{\partial_x n + n + n^2}{n(1+n)}$.
6. Solve $\partial_x n + n + n^2 = 0$ to identify the stationary states.

## Sources

- A. S. Kompaneets, "The establishment of thermal equilibrium between quanta and electrons", Soviet Physics JETP 4 (1957), 730–737; Russian original Zhurnal Eksperimental'noi i Teoreticheskoi Fiziki 31 (1956), 876–885. Derivation of the equation.
- G. B. Rybicki and A. P. Lightman, Radiative Processes in Astrophysics, Wiley, New York, 1979, ISBN 0-471-82759-2. Chapter 7, Compton scattering and the Kompaneets equation.
