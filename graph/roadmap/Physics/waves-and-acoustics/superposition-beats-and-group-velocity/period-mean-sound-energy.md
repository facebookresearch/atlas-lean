# Period-mean acoustic energy in terms of density amplitude

Consider linear sound in a uniform ideal gas at rest, with equilibrium density $\rho_0>0$ and adiabatic sound speed $c_0>0$. Take constant entropy, no viscosity or heat conduction, and no forcing or mass sources. For a single harmonic plane wave travelling along the positive $z$ axis, let $\omega>0$ be the angular frequency, $k=\omega/c_0$ and $T=2\pi/\omega$.

Use a complex density amplitude $A_0$ in the **real-part convention**: for position $z\in\mathbb R$ and time $t\in\mathbb R$ the density perturbation $\rho_1$, pressure perturbation $p_1$ and axial velocity $u$ are

$$
\rho_1(z,t)=\operatorname{Re}\!\left(A_0 e^{i(kz-\omega t)}\right),\qquad
p_1=c_0^2\rho_1,\qquad u=\frac{c_0}{\rho_0}\rho_1.
$$

Let $E$ be the sum of the kinetic and compressional densities in the [quadratic acoustic energy](../sound-in-gases/local-conservation-of-acoustic-energy.md). At each fixed $z$ its mean over a period is

$$
\frac{1}{T}\int_0^T E(z,t)\,dt=\frac{c_0^2|A_0|^2}{2\rho_0}.
$$

## Depends on

- [Linear acoustic equations](../acoustic-helmholtz-and-radiation/linearized-acoustic-helmholtz-equation.md)
- [Local conservation of acoustic energy](../sound-in-gases/local-conservation-of-acoustic-energy.md): the two terms in $E$.
- [Angular frequency](../frequency-wavenumber-and-wavelength/angular-frequency.md)
- [Mean over one period](../../../Analysis/ordinary-differential-equations/dependence-on-initial-data/period-mean.md): average $E(z,\cdot)$ over $[0,T]$.

## Proof depends on

- [Modulus of the complex exponential](../../../Analysis/special-functions/elementary-transcendental-functions/exponentials-logarithms-and-powers/real-and-complex-exponential-functions/modulus-of-the-complex-exponential.md): the spatial phase preserves the peak amplitude.
- [Mean product of peak waveforms](../../electromagnetism-and-circuits/circuit-theory/average-power-of-sinusoidal-signals/average-peak-waveform-mul-peak-waveform.md): take both phasors equal to $\overline{A_0 e^{ikz}}$ to use the positive time frequency.
- [Instantaneous energy partition for a progressive plane wave](../sound-in-gases/plane-sound-wave-energy.md)

## Sources

- G. T. Silva and H. Bruus, [*Acoustic interaction forces between small particles in an ideal fluid*](https://backend.orbit.dtu.dk/ws/files/103928787/PhysRevE.90.063007.pdf), Physical Review E **90** (2014), 063007, §II, (1a)–(2c), p. 063007-2, and §III.A, (13) and the energy scale following (14), p. 063007-4. The incident wave alone is used; their velocity amplitude $v_0$ is $c_0|A_0|/\rho_0$ here.
- H. Lamb, [*Hydrodynamics*](https://archive.org/details/hydrodynamics00lamb), sixth edition (1932), Dover printing (1945), Arts. 279–280, pp. 479–481, especially Art. 280 (5)–(9). Lamb uses displacement amplitude and integrates over one wavelength; here the same phase average is taken in time.
- S. W. Rienstra and A. Hirschberg, [*An Introduction to Acoustics*](https://sjoerdr.win.tue.nl/papers/boek.pdf#page=24), Eindhoven University of Technology, 6 September 2026, §2.2.2, (2.21)–(2.22) and footnote 5, p. 15; §2.7.2, (2.15), (2.77a)–(2.82), pp. 30–31. Their complex pressure convention uses the opposite sign in the exponential, so the corresponding amplitude is $c_0^2\overline{A_0}$.
