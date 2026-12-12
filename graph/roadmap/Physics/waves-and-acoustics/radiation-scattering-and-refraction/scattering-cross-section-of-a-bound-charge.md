# Scattering cross-section of a harmonically bound charge

A charge $q$ of mass $m$ bound at frequency $\omega_0$ with damping rate $\gamma$ scatters a plane wave of frequency $\omega$ with total cross-section $\sigma(\omega) = \frac{8\pi}{3}r_q^2\frac{\omega^4}{(\omega^2-\omega_0^2)^2+\gamma^2\omega^2}$, $r_q = q^2/(4\pi\varepsilon_0mc^2)$: Rayleigh's $\omega^4$ law far below resonance and Thomson's constant far above.

Model: $\ddot x+\gamma\dot x+\omega_0^2x = (q/m)E_0\cos\omega t$ with real $q$, $m>0$, $E_0\ne0$, $\omega_0\ge0$, $\gamma\ge0$, $\omega>0$, $(\omega^2-\omega_0^2)^2+\gamma^2\omega^2>0$, in the dipole approximation (displacement much smaller than the wavelength, nonrelativistic motion). The steady-state amplitude is $|\hat x| = (|q|\,|E_0|/m)\big/\sqrt{(\omega_0^2-\omega^2)^2+\gamma^2\omega^2}\ge0$, the mean scattered power is the [Larmor mean power](larmor-power-and-radiation-damping.md) $q^2\omega^4|\hat x|^2/(12\pi\varepsilon_0c^3)$, and the incident intensity is $\varepsilon_0c E_0^2/2$. Their ratio is $\sigma(\omega)$ above; it depends on $q$ only through $q^2$ and vanishes for $q = 0$. Consequently:

1. If $\omega_0>0$ and $\gamma\le\omega_0$, then $\sigma = \tfrac{8\pi}{3}r_q^2(\omega/\omega_0)^4\big(1+O((\omega/\omega_0)^2)\big)$ as $\omega/\omega_0\to0$, uniformly in $\gamma$; this is the Rayleigh regime.
2. As $\omega\to\infty$ with $\omega_0,\gamma$ fixed, $\sigma\to\tfrac{8\pi}{3}r_q^2$, the Thomson cross-section of a free charge ($\omega_0 = \gamma = 0$).

## Depends on

- [Larmor power and radiation damping of a bound charge](larmor-power-and-radiation-damping.md)

## Proof depends on

- [Larmor power and radiation damping of a bound charge](larmor-power-and-radiation-damping.md)

## Expansion

Divide the mean scattered power by the incident intensity and simplify $\frac{1}{6\pi\varepsilon_0^2m^2c^4} = \frac{8\pi}{3}\left(\frac{1}{4\pi\varepsilon_0mc^2}\right)^2$. The limits are the leading terms of the rational function. The $\omega^4$ law explains why scattered skylight is dominated by short wavelengths.

## Sources

- R. P. Feynman, R. B. Leighton and M. Sands, *The Feynman Lectures on Physics*, Vol. I, New Millennium Edition (Basic Books, 2010), online edition by the California Institute of Technology, Sec. 32-5: [Chapter 32](https://www.feynmanlectures.caltech.edu/I_32.html).
- J. W. Strutt (Lord Rayleigh), On the light from the sky, its polarization and colour, *The London, Edinburgh, and Dublin Philosophical Magazine and Journal of Science* 41 (1871) 107–120, [doi:10.1080/14786447108640452](https://doi.org/10.1080/14786447108640452).
