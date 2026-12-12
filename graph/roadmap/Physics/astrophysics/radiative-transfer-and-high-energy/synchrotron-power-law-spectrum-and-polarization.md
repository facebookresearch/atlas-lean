# Synchrotron power-law spectrum and polarization

An ultrarelativistic electron gyrating in a magnetic field radiates a spectrum given by a universal function of frequency divided by a critical frequency, with its two polarization components given by Bessel-function integrals. For a power-law electron distribution the summed spectrum is a power law whose index and linear polarization degree are fixed by the electron index.

Setting: Gaussian units; uniform magnetic field $B$; electrons of charge $e$, mass $m$, Lorentz factor $\gamma \gg 1$ and pitch angle $\alpha$; critical frequency $\omega_c = \frac{3}{2}\gamma^2\frac{eB}{mc}\sin\alpha$; $K_\nu$ denotes the modified Bessel function of the second kind; $F(x) = x\int_x^\infty K_{5/3}(\xi)\,d\xi$ and $G(x) = xK_{2/3}(x)$.

**Theorem (Westfold 1959; Ginzburg–Syrovatskii 1965).** The power per unit angular frequency emitted by one electron, averaged over its orbit, is

$$
P(\omega) = \frac{\sqrt{3}\,e^3 B\sin\alpha}{2\pi mc^2}\,F\!\left(\frac{\omega}{\omega_c}\right),
$$

and its components polarized perpendicular and parallel to the sky projection of the field are

$$
P_\perp(\omega), P_\parallel(\omega) = \frac{\sqrt{3}\,e^3 B\sin\alpha}{4\pi mc^2}\left[F(x) \pm G(x)\right], \qquad x = \frac{\omega}{\omega_c}.
$$

For electrons with $N(\gamma)\,d\gamma = C\gamma^{-p}\,d\gamma$ at fixed pitch angle, over a range wide enough that its ends do not contribute, and $p > 1/3$, the total power per unit volume per unit frequency is proportional to $\omega^{-(p-1)/2}$, with constant

$$
\frac{\sqrt{3}\,e^3 C B\sin\alpha}{2\pi mc^2(p+1)}\,\Gamma\!\left(\frac{p}{4} + \frac{19}{12}\right)\Gamma\!\left(\frac{p}{4} - \frac{1}{12}\right)\left(\frac{mc\,\omega}{3eB\sin\alpha}\right)^{-(p-1)/2},
$$

and the degree of linear polarization is $\Pi = \frac{p+1}{p + 7/3}$.

## Depends on

- [Larmor power and radiation damping](../../waves-and-acoustics/radiation-scattering-and-refraction/larmor-power-and-radiation-damping.md)

## Proof depends on

- [Larmor power and radiation damping](../../waves-and-acoustics/radiation-scattering-and-refraction/larmor-power-and-radiation-damping.md)

## Expansion

1. Compute the relativistic gyration orbit and the Liénard–Wiechert radiation field, and show that the emission is beamed into a cone of half-angle of order $1/\gamma$.
2. Express the spectrum of one pulse through Airy-type integrals and reduce them to $K_{1/3}$ and $K_{2/3}$, obtaining $F$ and $G$.
3. Prove the asymptotics $F(x) \sim \frac{4\pi}{\sqrt{3}\,\Gamma(1/3)}\left(\frac{x}{2}\right)^{1/3}$ as $x \to 0$ and $F(x) \sim \left(\frac{\pi}{2}\right)^{1/2}x^{1/2}e^{-x}$ as $x \to \infty$.
4. Change variables from $\gamma$ to $x$ in the power-law integral and use the Mellin transform below, together with the analogous formula for $G$:

    $$
    \int_0^\infty x^{s}F(x)\,dx = \frac{2^{s+1}}{s+2}\,\Gamma\!\left(\frac{s}{2} + \frac{7}{3}\right)\Gamma\!\left(\frac{s}{2} + \frac{2}{3}\right), \qquad s > -\frac{4}{3}.
    $$

5. Take the ratio of the integrated $G$ and $F$ terms to obtain $\Pi = (p+1)/(p + 7/3)$.

## Sources

- K. C. Westfold, "The polarization of synchrotron radiation", The Astrophysical Journal 130 (1959), 241 (bibcode 1959ApJ...130..241W). Polarized emission components.
- V. L. Ginzburg and S. I. Syrovatskii, "Cosmic magnetic bremsstrahlung (synchrotron radiation)", Soviet Physics Uspekhi 8 (1966), 674, doi:10.1070/PU1966v008n05ABEH003029; also Annual Review of Astronomy and Astrophysics 3 (1965), 297. Power-law spectra and polarization degree.
- G. B. Rybicki and A. P. Lightman, Radiative Processes in Astrophysics, Wiley, New York, 1979, ISBN 0-471-82759-2. Chapter 6, synchrotron radiation.
